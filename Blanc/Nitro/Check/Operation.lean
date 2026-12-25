import Blanc.Nitro.Check.View
import Blanc.Nitro.Wavm.Arithmetic

/-!
# The opcodes that the programs know
-/

namespace Blanc.Nitro.Check

open Jaune

/-- An instruction without its argument. -/
inductive Operation where
  | unreachable | nop | return | call | call_indirect
  | local_get | local_set | global_get | global_set
  | load (operation : Load) | store (operation : Store) | memory_size | memory_grow
  | drop | select | const (type : ValueType)
  | eqz (width : Width) | compare (width : Width) (operation : Comparison)
  | count (width : Width) (operation : BitCount)
  | compute (width : Width) (operation : Arithmetic) | convert (operation : Conversion)
  | init_frame | jump | jump_if | move_to_internal | move_from_internal | dup
  | cross_module_call | cross_module_forward | cross_module_internal_call
  | caller_module_internal_call
  | get_global_state_bytes32 | set_global_state_bytes32 | get_global_state_u64
  | set_global_state_u64 | read_preimage | read_inbox_message | halt_and_set_finished
  | link_module | unlink_module | new_cothread | pop_cothread | switch_thread
  deriving DecidableEq

/-- The operations with their opcodes. Deployed: the choice of a prover in `proveOneStep` and the
dispatch in each `executeOneStep`. Native: `execute`, `core`, `extended`, `host`, `math`. -/
def operations : List (Nat × Operation) :=
  [(0x00, .unreachable), (0x01, .nop), (0x0f, .return), (0x10, .call), (0x11, .call_indirect),
    (0x1a, .drop), (0x1b, .select), (0x20, .local_get), (0x21, .local_set), (0x23, .global_get),
    (0x24, .global_set),
    (0x28, .load .i32_load), (0x29, .load .i64_load), (0x2a, .load .f32_load),
    (0x2b, .load .f64_load), (0x2c, .load .i32_load8_s), (0x2d, .load .i32_load8_u),
    (0x2e, .load .i32_load16_s), (0x2f, .load .i32_load16_u), (0x30, .load .i64_load8_s),
    (0x31, .load .i64_load8_u), (0x32, .load .i64_load16_s), (0x33, .load .i64_load16_u),
    (0x34, .load .i64_load32_s), (0x35, .load .i64_load32_u),
    (0x36, .store .i32_store), (0x37, .store .i64_store), (0x38, .store .f32_store),
    (0x39, .store .f64_store), (0x3a, .store .i32_store8), (0x3b, .store .i32_store16),
    (0x3c, .store .i64_store8), (0x3d, .store .i64_store16), (0x3e, .store .i64_store32),
    (0x3f, .memory_size), (0x40, .memory_grow),
    (0x41, .const .i32), (0x42, .const .i64), (0x43, .const .f32), (0x44, .const .f64),
    (0x45, .eqz .w32),
    (0x46, .compare .w32 .eq), (0x47, .compare .w32 .ne), (0x48, .compare .w32 .lt_s),
    (0x49, .compare .w32 .lt_u), (0x4a, .compare .w32 .gt_s), (0x4b, .compare .w32 .gt_u),
    (0x4c, .compare .w32 .le_s), (0x4d, .compare .w32 .le_u), (0x4e, .compare .w32 .ge_s),
    (0x4f, .compare .w32 .ge_u),
    (0x50, .eqz .w64),
    (0x51, .compare .w64 .eq), (0x52, .compare .w64 .ne), (0x53, .compare .w64 .lt_s),
    (0x54, .compare .w64 .lt_u), (0x55, .compare .w64 .gt_s), (0x56, .compare .w64 .gt_u),
    (0x57, .compare .w64 .le_s), (0x58, .compare .w64 .le_u), (0x59, .compare .w64 .ge_s),
    (0x5a, .compare .w64 .ge_u),
    (0x67, .count .w32 .clz), (0x68, .count .w32 .ctz), (0x69, .count .w32 .popcnt),
    (0x6a, .compute .w32 .add), (0x6b, .compute .w32 .sub), (0x6c, .compute .w32 .mul),
    (0x6d, .compute .w32 .div_s), (0x6e, .compute .w32 .div_u), (0x6f, .compute .w32 .rem_s),
    (0x70, .compute .w32 .rem_u), (0x71, .compute .w32 .and), (0x72, .compute .w32 .or),
    (0x73, .compute .w32 .xor), (0x74, .compute .w32 .shl), (0x75, .compute .w32 .shr_s),
    (0x76, .compute .w32 .shr_u), (0x77, .compute .w32 .rotl), (0x78, .compute .w32 .rotr),
    (0x79, .count .w64 .clz), (0x7a, .count .w64 .ctz), (0x7b, .count .w64 .popcnt),
    (0x7c, .compute .w64 .add), (0x7d, .compute .w64 .sub), (0x7e, .compute .w64 .mul),
    (0x7f, .compute .w64 .div_s), (0x80, .compute .w64 .div_u), (0x81, .compute .w64 .rem_s),
    (0x82, .compute .w64 .rem_u), (0x83, .compute .w64 .and), (0x84, .compute .w64 .or),
    (0x85, .compute .w64 .xor), (0x86, .compute .w64 .shl), (0x87, .compute .w64 .shr_s),
    (0x88, .compute .w64 .shr_u), (0x89, .compute .w64 .rotl), (0x8a, .compute .w64 .rotr),
    (0xa7, .convert .i32_wrap_i64), (0xac, .convert .i64_extend_i32_s),
    (0xad, .convert .i64_extend_i32_u), (0xbc, .convert .i32_reinterpret_f32),
    (0xbd, .convert .i64_reinterpret_f64), (0xbe, .convert .f32_reinterpret_i32),
    (0xbf, .convert .f64_reinterpret_i64), (0xc0, .convert .i32_extend8_s),
    (0xc1, .convert .i32_extend16_s), (0xc2, .convert .i64_extend8_s),
    (0xc3, .convert .i64_extend16_s), (0xc4, .convert .i64_extend32_s),
    (0x8002, .init_frame), (0x8003, .jump), (0x8004, .jump_if), (0x8005, .move_to_internal),
    (0x8006, .move_from_internal), (0x8008, .dup), (0x8009, .cross_module_call),
    (0x800a, .caller_module_internal_call), (0x800b, .cross_module_forward),
    (0x800c, .cross_module_internal_call),
    (0x8010, .get_global_state_bytes32), (0x8011, .set_global_state_bytes32),
    (0x8012, .get_global_state_u64), (0x8013, .set_global_state_u64),
    (0x8020, .read_preimage), (0x8021, .read_inbox_message), (0x8022, .halt_and_set_finished),
    (0x8023, .link_module), (0x8024, .unlink_module),
    (0x8030, .new_cothread), (0x8031, .pop_cothread), (0x8032, .switch_thread)]

/-- The operation with this opcode. The programs revert for any other opcode. -/
def operation (opcode : Nat) : Option Operation := operations.lookup opcode

end Blanc.Nitro.Check
