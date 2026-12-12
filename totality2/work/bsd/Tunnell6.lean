/-
  bsd/Tunnell6.lean — T39 cycle 314 (goal G52, n = 1001–1200): Tunnell's counts for every squarefree 1001 ≤ n ≤ 1200
  (122 curves y² = x³ − n²x); the comparison with analytic ranks follows a2_cong6.

  Lean 4 core, rfl. For odd n: A = #{x² + 2y² + 8z² = n}, B = #{x² + 2y² + 32z² = n}; for even n = 2m:
  A = #{x² + 4y² + 8z² = m}, B = #{x² + 4y² + 32z² = m} (x, y, z ∈ ℤ). Tunnell (1983): A ≠ 2B ⇒ n is not
  congruent (unconditional, via Coates–Wiles); A = 2B ⇔ L(E_n, 1) = 0.
    tun_ne    A ≠ 2B for 44 n — not congruent (Tunnell's unconditional direction, cited)
    tun_eq    A = 2B for 78 n
-/
namespace Tunnell6

def w (x : Nat) : Nat := if x = 0 then 1 else 2

def isqrt (n : Nat) : Nat := go n (n + 1)
where go (n : Nat) : Nat → Nat
  | 0 => 0
  | f + 1 => if (f + 1) * (f + 1) ≤ n then f + 1 else go n f

/-- #{(x, y, z) ∈ ℤ³ : x² + b y² + c z² = n} -/
def cnt (n b c : Nat) : Nat :=
  let r := isqrt n + 1
  (List.range r).foldl (fun s x => (List.range r).foldl (fun s y => (List.range r).foldl (fun s z =>
    if x * x + b * (y * y) + c * (z * z) = n then s + w x * w y * w z else s) s) s) 0

def tA (n : Nat) : Nat := if n % 2 = 1 then cnt n 2 8 else cnt (n / 2) 4 8
def tB (n : Nat) : Nat := if n % 2 = 1 then cnt n 2 32 else cnt (n / 2) 4 32

def neList : List Nat := [1001, 1002, 1009, 1010, 1011, 1018, 1019, 1027, 1033, 1034, 1041, 1042, 1043, 1049, 1051, 1059, 1065, 1066, 1067, 1074, 1082, 1090, 1091, 1097, 1099, 1106, 1114, 1115, 1121, 1123, 1129, 1130, 1137, 1138, 1139, 1147, 1153, 1162, 1163, 1171, 1177, 1187, 1193, 1194]
def eqList : List Nat := [1003, 1005, 1006, 1007, 1013, 1015, 1021, 1022, 1023, 1030, 1031, 1037, 1038, 1039, 1045, 1046, 1047, 1054, 1055, 1057, 1061, 1063, 1069, 1070, 1073, 1077, 1079, 1081, 1085, 1086, 1087, 1093, 1094, 1095, 1101, 1102, 1103, 1105, 1109, 1110, 1111, 1113, 1117, 1118, 1119, 1122, 1126, 1131, 1133, 1135, 1141, 1142, 1145, 1146, 1149, 1151, 1154, 1155, 1157, 1158, 1159, 1165, 1166, 1167, 1169, 1173, 1174, 1178, 1181, 1182, 1185, 1186, 1189, 1190, 1191, 1195, 1198, 1199]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem tun_ne : neList.all (fun n => !(Nat.beq (tA n) (2 * tB n))) = true := rfl

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem tun_eq : eqList.all (fun n => Nat.beq (tA n) (2 * tB n)) = true := rfl

end Tunnell6

#print axioms Tunnell6.tun_ne
#print axioms Tunnell6.tun_eq
