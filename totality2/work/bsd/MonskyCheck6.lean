/-
  bsd/MonskyCheck6.lean — T39 cycle 311 (goal G49): Monsky's 2-Selmer matrix for squarefree 1001 ≤ n ≤ 1200, by rfl.
  s₂(n) = 0 for 27 of them (rank 0, Ш[2] = 0 with Monsky's theorem, cited); the other 95 values as listed
  (monsky.py). Comparison with the computed ranks: after a2_cong6 (goal G47).
-/
import bsd.MonskyCheck

namespace MonskyCheck6
open MonskyCheck

def zeroList : List Nat := [1001, 1010, 1018, 1019, 1034, 1041, 1051, 1059, 1066, 1074, 1082, 1090, 1091, 1099, 1114, 1115, 1121, 1123, 1130, 1137, 1147, 1162, 1163, 1171, 1177, 1187, 1194]
def posList : List (Nat × Nat) := [(1002, 2), (1003, 2), (1005, 1), (1006, 1), (1007, 1), (1009, 2), (1011, 2), (1013, 1), (1015, 1), (1021, 1), (1022, 1), (1023, 1), (1027, 2), (1030, 1), (1031, 1), (1033, 2), (1037, 1), (1038, 1), (1039, 1), (1042, 2), (1043, 2), (1045, 1), (1046, 1), (1047, 1), (1049, 2), (1054, 1), (1055, 1), (1057, 2), (1061, 1), (1063, 1), (1065, 2), (1067, 2), (1069, 1), (1070, 1), (1073, 2), (1077, 1), (1079, 1), (1081, 2), (1085, 1), (1086, 1), (1087, 1), (1093, 1), (1094, 1), (1095, 1), (1097, 2), (1101, 1), (1102, 1), (1103, 1), (1105, 2), (1106, 2), (1109, 1), (1110, 1), (1111, 1), (1113, 2), (1117, 1), (1118, 1), (1119, 1), (1122, 2), (1126, 1), (1129, 2), (1131, 2), (1133, 1), (1135, 1), (1138, 2), (1139, 2), (1141, 1), (1142, 1), (1145, 2), (1146, 2), (1149, 1), (1151, 1), (1153, 2), (1154, 2), (1155, 2), (1157, 1), (1158, 3), (1159, 1), (1165, 1), (1166, 1), (1167, 1), (1169, 2), (1173, 1), (1174, 1), (1178, 2), (1181, 1), (1182, 1), (1185, 2), (1186, 2), (1189, 1), (1190, 1), (1191, 1), (1193, 2), (1195, 2), (1198, 1), (1199, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero6 : zeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos6 : posList.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck6

#print axioms MonskyCheck6.sel_zero6
#print axioms MonskyCheck6.sel_pos6
