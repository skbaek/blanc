import Blanc.Lift.SolcPush
import Blanc.Lift.SpineReturn

/-! # USDC V2-family pause and separate blacklist guards

The paused flag is shared by all three implementations. Only V2 and V2.1
keep a blacklist at mapping slot three. -/

namespace Blanc.V4.Usdc.Guards

open Jaune Blanc.Lift Blanc.Lift.SolcPush

def shift : NextOp := .push (1 :: List.replicate 20 0) (by decide)

def account (i : Fin 16) (pc : UInt8 × UInt8) (fail pass : SFunc) : SFunc :=
  (.dest (.next addressMask (.next (.plain (.dup i))
    (.next (.plain .and) (.next (byte 0x00) (.next (.plain (.swap 0))
    (.next (.plain (.dup 1)) (.next (.plain .mstore) (.next (byte 0x03)
    (.next (byte 0x20) (.next (.plain .mstore) (.next (byte 0x40)
    (.next (.plain (.swap 0)) (.next (.plain .keccak256) (.next (.plain .sload)
    (.next (.plain (.dup i)) (.next (.plain (.swap 0)) (.next (byte 0xff)
    (.next (.plain .and) (.next (.plain .iszero) (.next (tag pc) (.branch fail pass))))))))))))))))))))))

def caller (pc : UInt8 × UInt8) (fail pass : SFunc) : SFunc :=
  (.dest (.next (.plain .caller) (.next (byte 0x00)
    (.next (.plain (.dup 1)) (.next (.plain (.dup 1)) (.next (.plain .mstore)
    (.next (byte 0x03) (.next (byte 0x20) (.next (.plain .mstore)
    (.next (byte 0x40) (.next (.plain (.swap 0)) (.next (.plain .keccak256)
    (.next (.plain .sload) (.next (byte 0xff) (.next (.plain .and)
    (.next (.plain .iszero) (.next (tag pc) (.branch fail pass))))))))))))))))))

def pause (pc : UInt8 × UInt8) (fail pass : SFunc) : SFunc :=
  (.dest (.next (byte 0x01) (.next (.plain .sload)
    (.next (byte 0x00) (.next (.plain (.swap 0)) (.next shift
    (.next (.plain (.swap 0)) (.next (.plain .div) (.next (byte 0xff)
    (.next (.plain .and) (.next (.plain .iszero) (.next (tag pc)
    (.branch fail pass)))))))))))))

def minter (pc : UInt8 × UInt8) (fail pass : SFunc) : SFunc :=
  (.dest (.next (.plain .caller) (.next (byte 0x00)
    (.next (.plain (.swap 0)) (.next (.plain (.dup 1)) (.next (.plain .mstore)
    (.next (byte 0x0c) (.next (byte 0x20) (.next (.plain .mstore)
    (.next (byte 0x40) (.next (.plain (.swap 0)) (.next (.plain .keccak256)
    (.next (.plain .sload) (.next (byte 0xff) (.next (.plain .and)
    (.next (tag pc) (.branch fail pass)))))))))))))))))

end Blanc.V4.Usdc.Guards
