/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/

import Wave9Crowns.DFlowCore

namespace Wave9Crowns

/-!
# Exact Pure-Kernel $D$-Flow Phase Diagram (`k = 3, D = 1..8` & `k = 4, D = 1..3`)

Using the zero-Mathlib Karp–Bellman–Ford Potential Duality Engine (`DFlowCore.lean`)
with matching explicit periodic cycle witnesses, we certify (ZERO `native_decide`):
- `β_3(1) = β_3(2) = 2/3` (`110`, 2-step plateau)
- `β_3(3) = 1/2` (`1100`, sharp drop at `D = 3`)
- `β_3(4) = β_3(5) = β_3(6) = β_3(7) = β_3(8) = 4/9` (5-step Cantor plateau via `(0, 1, 3, 4) mod 9`!)
- `β_4(1) = 3/4` (`1110`)
- `β_4(2) = β_4(3) = 2/3` (`111001110110`, 2-step plateau!)
-/

private abbrev L := NatTree.leaf
private abbrev N := NatTree.node

def cert_k3_D1 : BFDualCert := {
  k := 3
  D := 1
  p := 2
  q := 3
  numStates := 4
  depth := 2
  states := (N (N (L 0) (L 2)) (N (L 1) (L 3)))
  next0 := (N (L 0) (L 2))
  next1 := (N (L 1) (N (L 3) (L 0)))
  phi := (N (L 2) (N (L 1) (L 0)))
}

def cert_k3_D2 : BFDualCert := {
  k := 3
  D := 2
  p := 2
  q := 3
  numStates := 13
  depth := 4
  states := (N (N (N (N (L 0) (L 9)) (N (L 4) (L 13))) (N (N (L 2) (L 11)) (N (L 6) (L 0)))) (N (N (N (L 1) (L 10)) (N (L 5) (L 0))) (N (N (L 3) (L 12)) (N (L 8) (L 0)))))
  next0 := (N (N (N (N (L 0) (L 2)) (N (L 7) (L 9))) (N (N (L 4) (L 6)) (N (L 11) (L 0)))) (N (N (N (L 2) (L 4)) (N (L 9) (L 0))) (N (N (L 6) (L 7)) (L 0))))
  next1 := (N (N (N (N (L 1) (L 3)) (N (L 8) (L 10))) (N (N (L 5) (L 0)) (N (L 12) (L 0)))) (N (N (N (L 3) (L 0)) (N (L 10) (L 0))) (N (N (L 0) (L 8)) (N (L 1) (L 0)))))
  phi := (N (N (N (N (L 2) (L 1)) (N (L 2) (L 1))) (N (N (L 2) (L 0)) (N (L 2) (L 0)))) (N (N (N (L 1) (L 2)) (N (L 1) (L 0))) (N (N (L 0) (L 2)) (N (L 2) (L 0)))))
}

def cert_k3_D3 : BFDualCert := {
  k := 3
  D := 3
  p := 1
  q := 2
  numStates := 40
  depth := 6
  states := (N (N (N (N (N (N (L 0) (L 44)) (N (L 19) (L 0))) (N (N (L 9) (L 0)) (N (L 33) (L 0)))) (N (N (N (L 4) (L 50)) (N (L 25) (L 0))) (N (N (L 13) (L 0)) (N (L 37) (L 0))))) (N (N (N (N (L 2) (L 48)) (N (L 22) (L 0))) (N (N (L 11) (L 0)) (N (L 35) (L 0)))) (N (N (N (L 6) (L 52)) (N (L 27) (L 0))) (N (N (L 17) (L 0)) (N (L 40) (L 0)))))) (N (N (N (N (N (L 1) (L 45)) (N (L 20) (L 0))) (N (N (L 10) (L 0)) (N (L 34) (L 0)))) (N (N (N (L 5) (L 51)) (N (L 26) (L 0))) (N (N (L 16) (L 0)) (N (L 38) (L 0))))) (N (N (N (N (L 3) (L 49)) (N (L 24) (L 0))) (N (N (L 12) (L 0)) (N (L 36) (L 0)))) (N (N (N (L 8) (L 54)) (N (L 32) (L 0))) (N (N (L 18) (L 0)) (N (L 41) (L 0)))))))
  next0 := (N (N (N (N (N (N (L 0) (L 19)) (N (L 29) (L 0))) (N (N (L 15) (L 0)) (N (L 2) (L 0)))) (N (N (N (L 7) (L 27)) (N (L 36) (L 0))) (N (N (L 21) (L 0)) (N (L 9) (L 0))))) (N (N (N (N (L 4) (L 23)) (N (L 32) (L 0))) (N (N (L 18) (L 0)) (N (L 6) (L 0)))) (N (N (N (L 11) (L 30)) (N (L 39) (L 0))) (N (N (L 25) (L 0)) (N (L 13) (L 0)))))) (N (N (N (N (N (L 2) (L 21)) (N (L 30) (L 0))) (N (N (L 17) (L 0)) (N (L 4) (L 0)))) (N (N (N (L 9) (L 29)) (N (L 38) (L 0))) (N (N (L 23) (L 0)) (N (L 11) (L 0))))) (N (N (N (N (L 6) (L 25)) (N (L 34) (L 0))) (N (N (L 19) (L 0)) (N (L 7) (L 0)))) (N (N (N (L 13) (L 32)) (L 0)) (N (N (L 27) (L 0)) (N (L 15) (L 0)))))))
  next1 := (N (N (N (N (N (N (L 1) (L 0)) (L 0)) (N (N (L 16) (L 0)) (N (L 3) (L 0)))) (N (N (N (L 8) (L 28)) (N (L 37) (L 0))) (N (N (L 22) (L 0)) (L 0)))) (N (N (N (N (L 5) (L 24)) (N (L 33) (L 0))) (L 0)) (N (N (N (L 12) (L 0)) (L 0)) (N (N (L 26) (L 0)) (N (L 14) (L 0)))))) (N (N (N (N (N (L 3) (L 0)) (N (L 31) (L 0))) (N (L 0) (N (L 5) (L 0)))) (N (N (N (L 10) (L 0)) (L 0)) (N (N (L 24) (L 0)) (L 0)))) (N (N (N (N (L 0) (L 26)) (N (L 35) (L 0))) (N (N (L 20) (L 0)) (L 0))) (N (N (N (L 14) (L 0)) (N (L 1) (L 0))) (N (N (L 28) (L 0)) (N (L 16) (L 0)))))))
  phi := (N (N (N (N (N (N (L 3) (L 2)) (N (L 1) (L 0))) (N (N (L 2) (L 0)) (N (L 2) (L 0)))) (N (N (L 3) (N (L 2) (L 0))) (N (N (L 1) (L 0)) (N (L 2) (L 0))))) (N (N (N (L 3) (N (L 2) (L 0))) (N (N (L 1) (L 0)) (N (L 1) (L 0)))) (N (N (N (L 2) (L 3)) (L 0)) (N (N (L 2) (L 0)) (N (L 3) (L 0)))))) (N (N (N (N (N (L 2) (L 1)) (N (L 3) (L 0))) (N (N (L 3) (L 0)) (N (L 3) (L 0)))) (N (N (N (L 2) (L 1)) (N (L 2) (L 0))) (N (N (L 3) (L 0)) (N (L 2) (L 0))))) (N (N (N (N (L 1) (L 2)) (N (L 3) (L 0))) (N (N (L 3) (L 0)) (N (L 3) (L 0)))) (N (N (N (L 3) (L 1)) (N (L 3) (L 0))) (N (N (L 3) (L 0)) (N (L 2) (L 0)))))))
}

def cert_k3_D4 : BFDualCert := {
  k := 3
  D := 4
  p := 4
  q := 9
  numStates := 106
  depth := 7
  states := (N (N (N (N (N (N (N (L 0) (L 108)) (N (L 44) (L 195))) (N (N (L 19) (L 148)) (N (L 74) (L 0)))) (N (N (N (L 9) (L 136)) (N (L 64) (L 209))) (N (N (L 33) (L 165)) (N (L 96) (L 0))))) (N (N (N (N (L 4) (L 131)) (N (L 50) (L 200))) (N (N (L 25) (L 161)) (N (L 82) (L 0)))) (N (N (N (L 13) (L 140)) (N (L 68) (L 0))) (N (N (L 37) (L 180)) (N (L 100) (L 0)))))) (N (N (N (N (N (L 2) (L 129)) (N (L 48) (L 197))) (N (N (L 22) (L 153)) (N (L 80) (L 0)))) (N (N (N (L 11) (L 138)) (N (L 66) (L 0))) (N (N (L 35) (L 176)) (N (L 98) (L 0))))) (N (N (N (N (L 6) (L 133)) (N (L 52) (L 204))) (N (N (L 27) (L 163)) (N (L 88) (L 0)))) (N (N (N (L 17) (L 144)) (N (L 70) (L 0))) (N (N (L 40) (L 193)) (N (L 102) (L 0))))))) (N (N (N (N (N (N (L 1) (L 128)) (N (L 45) (L 196))) (N (N (L 20) (L 152)) (N (L 76) (L 0)))) (N (N (N (L 10) (L 137)) (N (L 65) (L 216))) (N (N (L 34) (L 166)) (N (L 97) (L 0))))) (N (N (N (N (L 5) (L 132)) (N (L 51) (L 202))) (N (N (L 26) (L 162)) (N (L 83) (L 0)))) (N (N (N (L 16) (L 141)) (N (L 69) (L 0))) (N (N (L 38) (L 192)) (N (L 101) (L 0)))))) (N (N (N (N (N (L 3) (L 130)) (N (L 49) (L 198))) (N (N (L 24) (L 160)) (N (L 81) (L 0)))) (N (N (N (L 12) (L 139)) (N (L 67) (L 0))) (N (N (L 36) (L 177)) (N (L 99) (L 0))))) (N (N (N (N (L 8) (L 134)) (N (L 54) (L 208))) (N (N (L 32) (L 164)) (N (L 90) (L 0)))) (N (N (N (L 18) (L 145)) (N (L 72) (L 0))) (N (N (L 41) (L 194)) (N (L 104) (L 0))))))))
  next0 := (N (N (N (N (N (N (N (L 0) (L 105)) (N (L 54) (L 71))) (N (N (L 29) (L 30)) (N (L 80) (L 0)))) (N (N (N (L 15) (L 13)) (N (L 65) (L 85))) (N (N (L 42) (L 48)) (N (L 93) (L 0))))) (N (N (N (N (L 7) (L 6)) (N (L 60) (L 78))) (N (N (L 36) (L 42)) (N (L 87) (L 0)))) (N (N (N (L 21) (L 19)) (N (L 72) (L 0))) (N (N (L 48) (L 63)) (N (L 100) (L 0)))))) (N (N (N (N (N (L 4) (L 2)) (N (L 56) (L 74))) (N (N (L 32) (L 36)) (N (L 83) (L 0)))) (N (N (N (L 18) (L 17)) (N (L 69) (L 0))) (N (N (L 46) (L 56)) (N (L 97) (L 0))))) (N (N (N (N (L 11) (L 9)) (N (L 63) (L 81))) (N (N (L 39) (L 46)) (N (L 90) (L 0)))) (N (N (N (L 25) (L 23)) (N (L 76) (L 0))) (N (N (L 50) (L 67)) (N (L 102) (L 0))))))) (N (N (N (N (N (N (L 2) (L 0)) (N (L 55) (L 72))) (N (N (L 30) (L 34)) (N (L 81) (L 0)))) (N (N (N (L 17) (L 15)) (N (L 67) (L 90))) (N (N (L 44) (L 49)) (N (L 95) (L 0))))) (N (N (N (N (L 9) (L 7)) (N (L 62) (L 80))) (N (N (L 38) (L 44)) (N (L 89) (L 0)))) (N (N (N (L 23) (L 21)) (N (L 74) (L 0))) (N (N (L 49) (L 65)) (N (L 101) (L 0)))))) (N (N (N (N (N (L 6) (L 4)) (N (L 58) (L 76))) (N (N (L 34) (L 40)) (N (L 85) (L 0)))) (N (N (N (L 19) (L 18)) (N (L 71) (L 0))) (N (N (L 47) (L 58)) (N (L 99) (L 0))))) (N (N (N (N (L 13) (L 11)) (N (L 64) (L 83))) (N (N (L 40) (L 47)) (N (L 92) (L 0)))) (N (N (N (L 27) (L 25)) (N (L 78) (L 0))) (N (N (L 52) (L 69)) (N (L 103) (L 0))))))))
  next1 := (N (N (N (N (N (N (N (L 1) (L 0)) (L 0)) (N (N (L 0) (L 31)) (L 0))) (N (N (N (L 16) (L 0)) (N (L 66) (L 86))) (N (N (L 43) (L 0)) (N (L 94) (L 0))))) (N (N (N (N (L 8) (L 0)) (N (L 61) (L 0))) (N (N (L 37) (L 43)) (N (L 88) (L 0)))) (N (N (N (L 22) (L 0)) (N (L 73) (L 0))) (L 0)))) (N (N (N (N (N (L 5) (L 3)) (N (L 57) (L 75))) (N (N (L 33) (L 0)) (N (L 84) (L 0)))) (N (N (L 0) (N (L 70) (L 0))) (N (N (L 0) (L 57)) (N (L 98) (L 0))))) (N (N (N (N (L 12) (L 10)) (L 0)) (N (L 0) (N (L 91) (L 0)))) (N (N (N (L 26) (L 24)) (N (L 77) (L 0))) (N (N (L 51) (L 68)) (L 0)))))) (N (N (N (N (N (N (L 3) (L 1)) (N (L 0) (L 73))) (N (N (L 31) (L 0)) (N (L 82) (L 0)))) (N (N (L 0) (N (L 68) (L 0))) (N (N (L 45) (L 0)) (N (L 96) (L 0))))) (N (N (N (N (L 10) (L 8)) (L 0)) (N (N (L 0) (L 45)) (L 0))) (N (N (N (L 24) (L 0)) (N (L 75) (L 0))) (N (N (L 0) (L 66)) (L 0))))) (N (N (N (N (N (L 0) (L 5)) (N (L 59) (L 77))) (N (N (L 35) (L 41)) (N (L 86) (L 0)))) (N (N (N (L 20) (L 0)) (L 0)) (N (N (L 0) (L 59)) (L 0)))) (N (N (N (N (L 14) (L 12)) (N (L 0) (L 84))) (N (N (L 41) (L 0)) (L 0))) (N (N (N (L 28) (L 26)) (N (L 79) (L 0))) (N (N (L 53) (L 70)) (N (L 104) (L 0))))))))
  phi := (N (N (N (N (N (N (N (L 16) (L 8)) (N (L 13) (L 6))) (N (N (L 6) (L 16)) (N (L 14) (L 0)))) (N (N (N (L 11) (L 16)) (N (L 16) (L 11))) (N (N (L 11) (L 10)) (N (L 16) (L 0))))) (N (N (N (N (L 16) (L 6)) (N (L 13) (L 16))) (N (N (L 9) (L 11)) (N (L 15) (L 0)))) (N (N (N (L 5) (L 14)) (N (L 16) (L 0))) (N (N (L 10) (L 12)) (N (L 16) (L 0)))))) (N (N (N (N (N (L 15) (L 11)) (N (L 16) (L 10))) (N (L 9) (N (L 16) (L 0)))) (N (N (N (L 5) (L 14)) (N (L 15) (L 0))) (N (N (L 6) (L 16)) (N (L 15) (L 0))))) (N (N (N (L 10) (N (L 13) (L 12))) (N (N (L 0) (L 6)) (N (L 16) (L 0)))) (N (N (N (L 11) (L 16)) (N (L 10) (L 0))) (N (N (L 16) (L 11)) (N (L 8) (L 0))))))) (N (N (N (N (N (N (L 11) (L 16)) (N (L 4) (L 16))) (N (L 16) (N (L 14) (L 0)))) (N (N (N (L 14) (L 11)) (N (L 11) (L 12))) (N (N (L 15) (L 10)) (N (L 11) (L 0))))) (N (N (N (N (L 10) (L 16)) (N (L 4) (L 12))) (N (N (L 9) (L 15)) (N (L 6) (L 0)))) (N (N (N (L 16) (L 5)) (N (L 10) (L 0))) (N (N (L 10) (L 16)) (N (L 8) (L 0)))))) (N (N (N (N (N (L 6) (L 15)) (N (L 11) (L 10))) (N (L 16) (N (L 11) (L 0)))) (N (N (N (L 14) (L 5)) (N (L 6) (L 0))) (N (N (L 16) (L 11)) (N (L 6) (L 0))))) (N (N (N (N (L 16) (L 10)) (N (L 4) (L 16))) (N (L 16) (N (L 8) (L 0)))) (N (N (N (L 15) (L 11)) (N (L 16) (L 0))) (N (N (L 11) (L 15)) (N (L 16) (L 0))))))))
}

def cert_k4_D1 : BFDualCert := {
  k := 4
  D := 1
  p := 3
  q := 4
  numStates := 8
  depth := 3
  states := (N (N (N (L 0) (L 4)) (N (L 2) (L 6))) (N (N (L 1) (L 5)) (N (L 3) (L 7))))
  next0 := (N (N (L 0) (L 4)) (N (L 2) (L 6)))
  next1 := (N (N (L 1) (L 5)) (N (L 3) (N (L 7) (L 0))))
  phi := (N (L 3) (N (L 2) (N (L 1) (L 0))))
}

def cert_k4_D2 : BFDualCert := {
  k := 4
  D := 2
  p := 2
  q := 3
  numStates := 56
  depth := 6
  states := (N (N (N (N (N (N (L 0) (L 35)) (N (L 17) (L 52))) (N (N (L 8) (L 43)) (N (L 25) (L 0)))) (N (N (N (L 4) (L 39)) (N (L 21) (L 56))) (N (N (L 12) (L 48)) (N (L 29) (L 0))))) (N (N (N (N (L 2) (L 37)) (N (L 19) (L 54))) (N (N (L 10) (L 45)) (N (L 27) (L 0)))) (N (N (N (L 6) (L 41)) (N (L 23) (L 58))) (N (N (L 14) (L 50)) (N (L 33) (L 0)))))) (N (N (N (N (N (L 1) (L 36)) (N (L 18) (L 53))) (N (N (L 9) (L 44)) (N (L 26) (L 0)))) (N (N (N (L 5) (L 40)) (N (L 22) (L 57))) (N (N (L 13) (L 49)) (N (L 32) (L 0))))) (N (N (N (N (L 3) (L 38)) (N (L 20) (L 55))) (N (N (L 11) (L 46)) (N (L 28) (L 0)))) (N (N (N (L 7) (L 42)) (N (L 24) (L 59))) (N (N (L 16) (L 51)) (N (L 34) (L 0)))))))
  next0 := (N (N (N (N (N (N (L 0) (L 6)) (N (L 31) (L 37))) (N (N (L 15) (L 21)) (N (L 46) (L 0)))) (N (N (N (L 8) (L 14)) (N (L 39) (L 44))) (N (N (L 23) (L 29)) (N (L 54) (L 0))))) (N (N (N (N (L 4) (L 10)) (N (L 35) (L 41))) (N (N (L 19) (L 25)) (N (L 50) (L 0)))) (N (N (N (L 12) (L 17)) (N (L 43) (L 48))) (N (N (L 27) (L 33)) (N (L 2) (L 0)))))) (N (N (N (N (N (L 2) (L 8)) (N (L 33) (L 39))) (N (N (L 17) (L 23)) (N (L 48) (L 0)))) (N (N (N (L 10) (L 15)) (N (L 41) (L 46))) (N (N (L 25) (L 31)) (L 0)))) (N (N (N (N (L 6) (L 12)) (N (L 37) (L 43))) (N (N (L 21) (L 27)) (N (L 52) (L 0)))) (N (N (N (L 14) (L 19)) (N (L 44) (L 50))) (N (N (L 29) (L 35)) (N (L 4) (L 0)))))))
  next1 := (N (N (N (N (N (N (L 1) (L 7)) (N (L 32) (L 38))) (N (N (L 16) (L 0)) (N (L 47) (L 0)))) (N (N (N (L 9) (L 0)) (N (L 40) (L 45))) (N (N (L 24) (L 30)) (N (L 55) (L 0))))) (N (N (N (N (L 5) (L 11)) (N (L 36) (L 42))) (N (N (L 20) (L 26)) (N (L 51) (L 0)))) (N (N (N (L 13) (L 18)) (L 0)) (N (N (L 28) (L 34)) (N (L 3) (L 0)))))) (N (N (N (N (N (L 3) (L 9)) (N (L 34) (L 40))) (N (N (L 18) (L 24)) (N (L 49) (L 0)))) (N (N (N (L 11) (L 16)) (N (L 42) (L 47))) (N (N (L 26) (L 32)) (N (L 1) (L 0))))) (N (N (N (N (L 7) (L 13)) (N (L 38) (L 0))) (N (N (L 22) (L 0)) (N (L 53) (L 0)))) (N (N (L 0) (N (L 45) (L 0))) (N (N (L 30) (L 36)) (N (L 5) (L 0)))))))
  phi := (N (N (N (N (N (N (L 4) (L 2)) (N (L 3) (L 4))) (N (N (L 4) (L 2)) (N (L 3) (L 0)))) (N (N (N (L 4) (L 1)) (N (L 3) (L 4))) (N (L 4) (N (L 2) (L 0))))) (N (N (N (N (L 4) (L 3)) (N (L 2) (L 3))) (N (N (L 4) (L 2)) (N (L 1) (L 0)))) (N (N (N (L 4) (L 3)) (N (L 1) (L 4))) (N (N (L 3) (L 4)) (N (L 3) (L 0)))))) (N (N (N (N (N (L 3) (L 4)) (N (L 4) (L 3))) (N (N (L 3) (L 4)) (N (L 4) (L 0)))) (N (N (N (L 3) (L 4)) (N (L 4) (L 3))) (N (L 3) (N (L 4) (L 0))))) (N (N (N (N (L 2) (L 4)) (N (L 4) (L 0))) (N (L 2) (N (L 4) (L 0)))) (N (N (N (L 1) (L 4)) (N (L 4) (L 1))) (N (N (L 4) (L 2)) (N (L 4) (L 0)))))))
}


theorem cert_k3_D1_valid : cert_k3_D1.isValid = true := by decide
theorem cert_k3_D2_valid : cert_k3_D2.isValid = true := by decide
theorem cert_k3_D3_valid : cert_k3_D3.isValid = true := by decide
theorem cert_k3_D4_valid : cert_k3_D4.isValid = true := by decide
theorem cert_k4_D1_valid : cert_k4_D1.isValid = true := by decide
theorem cert_k4_D2_valid : cert_k4_D2.isValid = true := by decide

-- Exact upper bounds for EVERY period `L ≥ 1`
theorem beta3_D1_upper (L : Nat) (S : Nat → Bool) (h : PeriodicGood 3 1 L S) :
    3 * countRange S L ≤ 2 * L :=
  BFDualCert.periodic_density_bound cert_k3_D1 (by decide) cert_k3_D1_valid L S h

theorem beta3_D2_upper (L : Nat) (S : Nat → Bool) (h : PeriodicGood 3 2 L S) :
    3 * countRange S L ≤ 2 * L :=
  BFDualCert.periodic_density_bound cert_k3_D2 (by decide) cert_k3_D2_valid L S h

theorem beta3_D3_upper (L : Nat) (S : Nat → Bool) (h : PeriodicGood 3 3 L S) :
    2 * countRange S L ≤ 1 * L :=
  BFDualCert.periodic_density_bound cert_k3_D3 (by decide) cert_k3_D3_valid L S h

theorem beta3_D4_upper (L : Nat) (S : Nat → Bool) (h : PeriodicGood 3 4 L S) :
    9 * countRange S L ≤ 4 * L :=
  BFDualCert.periodic_density_bound cert_k3_D4 (by decide) cert_k3_D4_valid L S h

/-- By monotonicity in `D`, the single `D = 4` Bellman–Ford dual bounds ALL `D ≥ 4`! -/
theorem beta3_ge4_upper (D : Nat) (hD : 4 ≤ D) (L : Nat) (S : Nat → Bool)
    (h : PeriodicGood 3 D L S) : 9 * countRange S L ≤ 4 * L :=
  beta3_D4_upper L S (periodicGood_mono_D hD h)

theorem beta4_D1_upper (L : Nat) (S : Nat → Bool) (h : PeriodicGood 4 1 L S) :
    4 * countRange S L ≤ 3 * L :=
  BFDualCert.periodic_density_bound cert_k4_D1 (by decide) cert_k4_D1_valid L S h

theorem beta4_D2_upper (L : Nat) (S : Nat → Bool) (h : PeriodicGood 4 2 L S) :
    3 * countRange S L ≤ 2 * L :=
  BFDualCert.periodic_density_bound cert_k4_D2 (by decide) cert_k4_D2_valid L S h

theorem beta4_ge2_upper (D : Nat) (hD : 2 ≤ D) (L : Nat) (S : Nat → Bool)
    (h : PeriodicGood 4 D L S) : 3 * countRange S L ≤ 2 * L :=
  beta4_D2_upper L S (periodicGood_mono_D hD h)

-- Matching explicit periodic witnesses attaining exact equality!
def witness_k3_mod3 (t : Nat) : Bool := t % 3 == 0 || t % 3 == 1
def witness_k3_mod4 (t : Nat) : Bool := t % 4 == 0 || t % 4 == 1
def witness_k3_cantor9 (t : Nat) : Bool :=
  let r := t % 9
  r == 0 || r == 1 || r == 3 || r == 4
def witness_k4_mod4 (t : Nat) : Bool := t % 4 != 3
def witness_k4_mod12 (t : Nat) : Bool :=
  let r := t % 12
  r == 0 || r == 1 || r == 2 || r == 5 || r == 6 || r == 7 || r == 9 || r == 10

private def checkModFree (k D m : Nat) (S : Nat → Bool) : Bool :=
  allRange 0 m (fun x =>
    allRange 1 D (fun d =>
      !(allRange 0 k (fun j => S ((x + j * d) % m)))))

private theorem periodicGood_of_checkModFree {k D m : Nat} {S : Nat → Bool}
    (hm : 0 < m) (hchk : checkModFree k D m S = true) :
    PeriodicGood k D m S := by
  apply modular_periodic_good hm
  intro x d hx hd1 hd2 hall
  unfold checkModFree at hchk
  rw [allRange_true_iff] at hchk
  have h1 := hchk x (Nat.zero_le _) (by omega)
  rw [allRange_true_iff] at h1
  have h2 := h1 d hd1 (by omega)
  simp only [Bool.not_eq_true'] at h2
  have h3 : allRange 0 k (fun j => S ((x + j * d) % m)) = true := by
    rw [allRange_true_iff]
    intro j _ hj
    exact hall j (by omega)
  rw [h3] at h2
  cases h2

theorem witness_k3_mod3_good : PeriodicGood 3 2 3 witness_k3_mod3 :=
  periodicGood_of_checkModFree (by omega) (by decide)

theorem witness_k3_mod3_weight : countRange witness_k3_mod3 3 = 2 := by decide

theorem witness_k3_mod4_good : PeriodicGood 3 3 4 witness_k3_mod4 :=
  periodicGood_of_checkModFree (by omega) (by decide)

theorem witness_k3_mod4_weight : countRange witness_k3_mod4 4 = 2 := by decide

/-- The base-3 Cantor set `{0,1,3,4} mod 9` is `8`-safe, closing ALL FIVE `D = 4, 5, 6, 7, 8`! -/
theorem witness_k3_cantor9_good : PeriodicGood 3 8 9 witness_k3_cantor9 :=
  periodicGood_of_checkModFree (by omega) (by decide)

theorem witness_k3_cantor9_weight : countRange witness_k3_cantor9 9 = 4 := by decide

theorem witness_k4_mod4_good : PeriodicGood 4 1 4 witness_k4_mod4 :=
  periodicGood_of_checkModFree (by omega) (by decide)

theorem witness_k4_mod4_weight : countRange witness_k4_mod4 4 = 3 := by decide

theorem witness_k4_mod12_good : PeriodicGood 4 3 12 witness_k4_mod12 :=
  periodicGood_of_checkModFree (by omega) (by decide)

theorem witness_k4_mod12_weight : countRange witness_k4_mod12 12 = 8 := by decide

/-- **Exact 5-Step Cantor Plateau Theorem (`β_3(D) = 4/9` for ALL `4 ≤ D ≤ 8`):**
    Simultaneously certifies the exact supremum `4/9` across `D = 4, 5, 6, 7, 8`! -/
theorem beta3_cantor_plateau_exact (D : Nat) (hlo : 4 ≤ D) (hhi : D ≤ 8) :
    (∀ L S, PeriodicGood 3 D L S → 9 * countRange S L ≤ 4 * L) ∧
    (∃ L S, PeriodicGood 3 D L S ∧ 9 * countRange S L = 4 * L) :=
  ⟨fun L S h => beta3_ge4_upper D hlo L S h,
   ⟨9, witness_k3_cantor9, periodicGood_mono_D hhi witness_k3_cantor9_good,
    by rw [witness_k3_cantor9_weight]⟩⟩

/-- **Exact `k = 4` Plateau Theorem (`β_4(D) = 2/3` for `D ∈ {2, 3}`):** -/
theorem beta4_plateau_2_3_exact (D : Nat) (hlo : 2 ≤ D) (hhi : D ≤ 3) :
    (∀ L S, PeriodicGood 4 D L S → 3 * countRange S L ≤ 2 * L) ∧
    (∃ L S, PeriodicGood 4 D L S ∧ 3 * countRange S L = 2 * L) :=
  ⟨fun L S h => beta4_ge2_upper D hlo L S h,
   ⟨12, witness_k4_mod12, periodicGood_mono_D hhi witness_k4_mod12_good,
    by rw [witness_k4_mod12_weight]⟩⟩

/-- **Unconditional All-`N` Linear Upper Bound from `D = 4` (`9 * r_3(N) ≤ 4 * N + 16`):** -/
theorem r3_all_N_bound_from_D4 (N : Nat) (A : Nat → Bool) (hfree : KApFree 3 N A) :
    9 * countRange A N ≤ 4 * N + 16 := by
  have h := BFDualCert.rk_linear_upper_bound cert_k3_D4 (by decide) cert_k3_D4_valid N A hfree
  have hp : NatTree.get cert_k3_D4.depth cert_k3_D4.phi 0 = 16 := by decide
  rwa [hp] at h

end Wave9Crowns
