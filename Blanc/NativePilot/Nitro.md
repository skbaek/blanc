# Arbitrum Nitro one-step verifier

[Native.lean](Nitro/Native.lean) defines one contract that takes the place
of five: the entry `OneStepProofEntry` and its four provers. It offers
`proveOneStep`, `getStartMachineHash` and `getMachineHash`. It is written
in the [native block DSL](../../docs/COMMON_API.md#c8-i-need-to-write-a-program-in-blanc-and-run-its-compiled-bytes).

The reference is the [Ethereum OneStepProofEntry](https://etherscan.io/address/0x4397fE1E959Ba81B9D5f1A9679Ddd891955A42d6#code)
and its four targets at Ethereum block 26,631,703. The corresponding
[Solidity sources](https://github.com/OffchainLabs/nitro-contracts/tree/780366a0c40caf694ed544a6a1d52c0de56573ba/src/osp)
define the ABI and commitment format. The challenge manager, the bridge
and the WAVM execution environment remain external.

## Using the program

```lean
import Blanc.NativePilot.Nitro.Native

open Blanc.NativePilot.Nitro Blanc.NativePilot.Blocks

#eval (image runtime hot).map List.length
#eval initCode.map List.length
```

* `program` returns a linked `Except String ProgOpt`. It needs a chain with
  PUSH0, MCOPY and CLZ, as Ethereum mainnet has. HostIO also uses the
  standard precompiles for SHA-256 and point evaluation. It computes
  the power of the blob domain generator inline with MULMOD.
* `initCode` is the whole creation code. The constructor takes no arguments,
  refuses value and writes no storage.
* [Code.lean](Nitro/Code.lean) holds the 6,215 bytes of the runtime as a
  literal. [CodeCheck.lean](Nitro/CodeCheck.lean) proves that the program
  links to them (`image_runtime`, `compile_linked`) and that a run of the
  linked program is a run of these bytes (`run_code`).
  `python3 scripts/nitro_native_code.py check` compares their number and
  digest with the published image.
* [NitroNativeExport.lean](../../scripts/NitroNativeExport.lean) prints both
  images and a block map. An opcode number, a routine number and a byte
  offset are different things.

## How one step runs

`proveOneStep` reads the packed proof and returns a hash. In memory the
machine, the module and the value stacks keep the packed form of the proof,
so they are copied in a few pieces and the machine and the module are hashed
in place. A value is a tag byte and a word. `commit` is the single way out.
It hashes the machine again, in the same blocks as the check before the step.

A value tag from the proof is checked where the value is hashed. So the
stacks of a stopped machine are hashed too, although its hash does not
contain them.

| Stage | Source | Work |
| --- | --- | --- |
| Input | [Entry](Nitro/Entry.lean) | Check the ABI, the packed machine and the before hash. Handle stopped machines, restart and the step limit. |
| Authentication | [Commitments](Nitro/Commitments.lean) | Read and hash the stacks, fold Merkle paths, authenticate the current module, instruction chunk and function. |
| State | [State](Nitro/State.lean) | Lay out memory, pop and push checked operands, encode return and failure bytes. |
| Control | [Core](Nitro/Core.lean) | Execute variables, calls, frames, branches and stack transfers. |
| Integers | [Math](Nitro/Math.lean) | Apply 32-bit or 64-bit operations, comparisons, shifts, rotations and conversions. |
| Linear memory | [Memory](Nitro/Memory.lean) | Execute page operations and little-endian loads and stores. A crossing store checks the second leaf against the intermediate root. |
| HostIO | [Host](Nitro/Host.lean), [Input](Nitro/Input.lean), [Modules](Nitro/Modules.lean) | Update global state and cothreads, handle preimages and inbox messages, link or unlink modules. |

Comments on blocks give the stack with the top word first.

A changed module must be rehashed at the **original** module index.
A control transfer can change the index without changing the module.
A WAVM trap can produce a successful EVM return, including a recovery
into the main thread. Invalid authentication instead causes an EVM revert.

The preimage of a machine hash extends over the three words before the packed
machine, which hold nothing before and after an instruction. The memory
layout in [State.lean](Nitro/State.lean) names them. Check it before giving
a word a new use.

## What a caller can notice

The aim is practical equivalence: the same output for every step that
succeeds, the same decision to accept or reject, and the same revert reason
whenever only one thing is wrong with the input. These are the known
differences from the five deployed contracts.

* The provers' function `executeOneStep` and the entry's four prover getters
  do not exist. A call to them reverts without data. The challenge manager
  uses neither. The constructor takes no prover addresses.
* An input with several faults can be rejected for a different one of them.
  A wrong length in a proof counts as several, since the rest is then
  misread. The same holds for a proof that ends early in calldata that
  continues with nonzero bytes.
* The bridge sees this contract as its caller, at a smaller call depth and
  with a different gas supply.

There is no proof yet that a step is computed correctly, nor of equivalence
with the deployed contracts. The evidence is a finite comparison with the
deployed code, and it assumes ordinary accumulator getters, standard
precompiles and enough gas.
