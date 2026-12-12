/-
  bsd/CongruentTriangle2.lean — T39 (continuation of bsd/CongruentTriangle, cycle 2012): the congruent-number
  certificates of the blocks after 159801–160000 (CongruentPoints806 …, Rank2Cert797 …), checked by rfl with the
  certificate machinery of CongruentTriangle (cert_sound, all_cert). Split off to keep each import list short;
  new blocks are added here (tools/tri_add.py).
-/
import bsd.CongruentTriangle
import bsd.CongruentPoints1205
import bsd.Rank2Cert1196
import bsd.CongruentPoints1204
import bsd.Rank2Cert1195
import bsd.CongruentPoints1203
import bsd.Rank2Cert1194
import bsd.CongruentPoints1202
import bsd.Rank2Cert1193
import bsd.CongruentPoints1201
import bsd.Rank2Cert1192
import bsd.CongruentPoints1200
import bsd.Rank2Cert1191
import bsd.CongruentPoints1199
import bsd.Rank2Cert1190
import bsd.CongruentPoints1198
import bsd.Rank2Cert1189
import bsd.CongruentPoints1197
import bsd.Rank2Cert1188
import bsd.CongruentPoints1196
import bsd.Rank2Cert1187
import bsd.CongruentPoints1195
import bsd.Rank2Cert1186
import bsd.CongruentPoints1194
import bsd.Rank2Cert1185
import bsd.CongruentPoints1193
import bsd.Rank2Cert1184
import bsd.CongruentPoints1192
import bsd.Rank2Cert1183
import bsd.CongruentPoints1191
import bsd.Rank2Cert1182
import bsd.CongruentPoints1190
import bsd.Rank2Cert1181
import bsd.CongruentPoints1189
import bsd.Rank2Cert1180
import bsd.CongruentPoints1188
import bsd.Rank2Cert1179
import bsd.CongruentPoints1187
import bsd.Rank2Cert1178
import bsd.CongruentPoints1186
import bsd.Rank2Cert1177
import bsd.CongruentPoints1185
import bsd.Rank2Cert1176
import bsd.CongruentPoints1184
import bsd.Rank2Cert1175
import bsd.CongruentPoints1183
import bsd.Rank2Cert1174
import bsd.CongruentPoints1182
import bsd.Rank2Cert1173
import bsd.CongruentPoints1181
import bsd.Rank2Cert1172
import bsd.CongruentPoints1180
import bsd.Rank2Cert1171
import bsd.CongruentPoints1179
import bsd.Rank2Cert1170
import bsd.CongruentPoints1178
import bsd.Rank2Cert1169
import bsd.CongruentPoints1177
import bsd.Rank2Cert1168
import bsd.CongruentPoints1176
import bsd.Rank2Cert1167
import bsd.CongruentPoints1175
import bsd.Rank2Cert1166
import bsd.CongruentPoints1174
import bsd.Rank2Cert1165
import bsd.CongruentPoints1173
import bsd.Rank2Cert1164
import bsd.CongruentPoints1172
import bsd.Rank2Cert1163
import bsd.CongruentPoints1171
import bsd.Rank2Cert1162
import bsd.CongruentPoints1170
import bsd.Rank2Cert1161
import bsd.CongruentPoints1169
import bsd.Rank2Cert1160
import bsd.CongruentPoints1168
import bsd.Rank2Cert1159
import bsd.CongruentPoints1167
import bsd.Rank2Cert1158
import bsd.CongruentPoints1166
import bsd.Rank2Cert1157
import bsd.CongruentPoints1165
import bsd.Rank2Cert1156
import bsd.CongruentPoints1164
import bsd.Rank2Cert1155
import bsd.CongruentPoints1163
import bsd.Rank2Cert1154
import bsd.CongruentPoints1162
import bsd.Rank2Cert1153
import bsd.CongruentPoints1161
import bsd.Rank2Cert1152
import bsd.CongruentPoints1160
import bsd.Rank2Cert1151
import bsd.CongruentPoints1159
import bsd.Rank2Cert1150
import bsd.CongruentPoints1158
import bsd.Rank2Cert1149
import bsd.CongruentPoints1157
import bsd.Rank2Cert1148
import bsd.CongruentPoints1156
import bsd.Rank2Cert1147
import bsd.CongruentPoints1155
import bsd.Rank2Cert1146
import bsd.CongruentPoints1154
import bsd.Rank2Cert1145
import bsd.CongruentPoints1153
import bsd.Rank2Cert1144
import bsd.CongruentPoints1152
import bsd.Rank2Cert1143
import bsd.CongruentPoints1151
import bsd.Rank2Cert1142
import bsd.CongruentPoints1150
import bsd.Rank2Cert1141
import bsd.CongruentPoints1149
import bsd.Rank2Cert1140
import bsd.CongruentPoints1148
import bsd.Rank2Cert1139
import bsd.CongruentPoints1147
import bsd.Rank2Cert1138
import bsd.CongruentPoints1146
import bsd.Rank2Cert1137
import bsd.CongruentPoints1145
import bsd.Rank2Cert1136
import bsd.CongruentPoints1144
import bsd.Rank2Cert1135
import bsd.CongruentPoints1143
import bsd.Rank2Cert1134
import bsd.CongruentPoints1142
import bsd.Rank2Cert1133
import bsd.CongruentPoints1141
import bsd.Rank2Cert1132
import bsd.CongruentPoints1140
import bsd.Rank2Cert1131
import bsd.CongruentPoints1139
import bsd.Rank2Cert1130
import bsd.CongruentPoints1138
import bsd.Rank2Cert1129
import bsd.CongruentPoints1137
import bsd.Rank2Cert1128
import bsd.CongruentPoints1136
import bsd.Rank2Cert1127
import bsd.CongruentPoints1135
import bsd.Rank2Cert1126
import bsd.CongruentPoints1134
import bsd.Rank2Cert1125
import bsd.CongruentPoints1133
import bsd.Rank2Cert1124
import bsd.CongruentPoints1132
import bsd.Rank2Cert1123
import bsd.CongruentPoints1131
import bsd.Rank2Cert1122
import bsd.CongruentPoints1130
import bsd.Rank2Cert1121
import bsd.CongruentPoints1129
import bsd.Rank2Cert1120
import bsd.CongruentPoints1128
import bsd.Rank2Cert1119
import bsd.CongruentPoints1127
import bsd.Rank2Cert1118
import bsd.CongruentPoints1126
import bsd.Rank2Cert1117
import bsd.CongruentPoints1125
import bsd.Rank2Cert1116
import bsd.CongruentPoints1124
import bsd.Rank2Cert1115
import bsd.CongruentPoints1123
import bsd.Rank2Cert1114
import bsd.CongruentPoints1122
import bsd.Rank2Cert1113
import bsd.CongruentPoints1121
import bsd.Rank2Cert1112
import bsd.CongruentPoints1120
import bsd.Rank2Cert1111
import bsd.CongruentPoints1119
import bsd.Rank2Cert1110
import bsd.CongruentPoints1118
import bsd.Rank2Cert1109
import bsd.CongruentPoints1117
import bsd.Rank2Cert1108
import bsd.CongruentPoints1116
import bsd.Rank2Cert1107
import bsd.CongruentPoints1115
import bsd.Rank2Cert1106
import bsd.CongruentPoints1114
import bsd.Rank2Cert1105
import bsd.CongruentPoints1113
import bsd.Rank2Cert1104
import bsd.CongruentPoints1112
import bsd.Rank2Cert1103
import bsd.CongruentPoints1111
import bsd.Rank2Cert1102
import bsd.CongruentPoints1110
import bsd.Rank2Cert1101
import bsd.CongruentPoints1109
import bsd.Rank2Cert1100
import bsd.CongruentPoints1108
import bsd.Rank2Cert1099
import bsd.CongruentPoints1107
import bsd.Rank2Cert1098
import bsd.CongruentPoints1106
import bsd.Rank2Cert1097
import bsd.CongruentPoints1105
import bsd.Rank2Cert1096
import bsd.CongruentPoints1104
import bsd.Rank2Cert1095
import bsd.CongruentPoints1103
import bsd.Rank2Cert1094
import bsd.CongruentPoints1102
import bsd.Rank2Cert1093
import bsd.CongruentPoints1101
import bsd.Rank2Cert1092
import bsd.CongruentPoints1100
import bsd.Rank2Cert1091
import bsd.CongruentPoints1099
import bsd.Rank2Cert1090
import bsd.CongruentPoints1098
import bsd.Rank2Cert1089
import bsd.CongruentPoints1097
import bsd.Rank2Cert1088
import bsd.CongruentPoints1096
import bsd.Rank2Cert1087
import bsd.CongruentPoints1095
import bsd.Rank2Cert1086
import bsd.CongruentPoints1094
import bsd.Rank2Cert1085
import bsd.CongruentPoints1093
import bsd.Rank2Cert1084
import bsd.CongruentPoints1092
import bsd.Rank2Cert1083
import bsd.CongruentPoints1091
import bsd.Rank2Cert1082
import bsd.CongruentPoints1090
import bsd.Rank2Cert1081
import bsd.CongruentPoints1089
import bsd.Rank2Cert1080
import bsd.CongruentPoints1088
import bsd.Rank2Cert1079
import bsd.CongruentPoints1087
import bsd.Rank2Cert1078
import bsd.CongruentPoints1086
import bsd.Rank2Cert1077
import bsd.CongruentPoints1085
import bsd.Rank2Cert1076
import bsd.CongruentPoints1084
import bsd.Rank2Cert1075
import bsd.CongruentPoints1083
import bsd.Rank2Cert1074
import bsd.CongruentPoints1082
import bsd.Rank2Cert1073
import bsd.CongruentPoints1081
import bsd.Rank2Cert1072
import bsd.CongruentPoints1080
import bsd.Rank2Cert1071
import bsd.CongruentPoints1079
import bsd.Rank2Cert1070
import bsd.CongruentPoints1078
import bsd.Rank2Cert1069
import bsd.CongruentPoints1077
import bsd.Rank2Cert1068
import bsd.CongruentPoints1076
import bsd.Rank2Cert1067
import bsd.CongruentPoints1075
import bsd.Rank2Cert1066
import bsd.CongruentPoints1074
import bsd.Rank2Cert1065
import bsd.CongruentPoints1073
import bsd.Rank2Cert1064
import bsd.CongruentPoints1072
import bsd.Rank2Cert1063
import bsd.CongruentPoints1071
import bsd.Rank2Cert1062
import bsd.CongruentPoints1070
import bsd.Rank2Cert1061
import bsd.CongruentPoints1069
import bsd.Rank2Cert1060
import bsd.CongruentPoints1068
import bsd.Rank2Cert1059
import bsd.CongruentPoints1067
import bsd.Rank2Cert1058
import bsd.CongruentPoints1066
import bsd.Rank2Cert1057
import bsd.CongruentPoints1065
import bsd.Rank2Cert1056
import bsd.CongruentPoints1064
import bsd.Rank2Cert1055
import bsd.CongruentPoints1063
import bsd.Rank2Cert1054
import bsd.CongruentPoints1062
import bsd.Rank2Cert1053
import bsd.CongruentPoints1061
import bsd.Rank2Cert1052
import bsd.CongruentPoints1060
import bsd.Rank2Cert1051
import bsd.CongruentPoints1059
import bsd.Rank2Cert1050
import bsd.CongruentPoints1058
import bsd.Rank2Cert1049
import bsd.CongruentPoints1057
import bsd.Rank2Cert1048
import bsd.CongruentPoints1056
import bsd.Rank2Cert1047
import bsd.CongruentPoints1055
import bsd.Rank2Cert1046
import bsd.CongruentPoints1054
import bsd.Rank2Cert1045
import bsd.CongruentPoints1053
import bsd.Rank2Cert1044
import bsd.CongruentPoints1052
import bsd.Rank2Cert1043
import bsd.CongruentPoints1051
import bsd.Rank2Cert1042
import bsd.CongruentPoints1050
import bsd.Rank2Cert1041
import bsd.CongruentPoints1049
import bsd.Rank2Cert1040
import bsd.CongruentPoints1048
import bsd.Rank2Cert1039
import bsd.CongruentPoints1047
import bsd.Rank2Cert1038
import bsd.CongruentPoints1046
import bsd.Rank2Cert1037
import bsd.CongruentPoints1045
import bsd.Rank2Cert1036
import bsd.CongruentPoints1044
import bsd.Rank2Cert1035
import bsd.CongruentPoints1043
import bsd.Rank2Cert1034
import bsd.CongruentPoints1042
import bsd.Rank2Cert1033
import bsd.CongruentPoints1041
import bsd.Rank2Cert1032
import bsd.CongruentPoints1040
import bsd.Rank2Cert1031
import bsd.CongruentPoints1039
import bsd.Rank2Cert1030
import bsd.CongruentPoints1038
import bsd.Rank2Cert1029
import bsd.CongruentPoints1037
import bsd.Rank2Cert1028
import bsd.CongruentPoints1036
import bsd.Rank2Cert1027
import bsd.CongruentPoints1035
import bsd.Rank2Cert1026
import bsd.CongruentPoints1034
import bsd.Rank2Cert1025
import bsd.CongruentPoints1033
import bsd.Rank2Cert1024
import bsd.CongruentPoints1032
import bsd.Rank2Cert1023
import bsd.CongruentPoints1031
import bsd.Rank2Cert1022
import bsd.CongruentPoints1030
import bsd.Rank2Cert1021
import bsd.CongruentPoints1029
import bsd.Rank2Cert1020
import bsd.CongruentPoints1028
import bsd.Rank2Cert1019
import bsd.CongruentPoints1027
import bsd.Rank2Cert1018
import bsd.CongruentPoints1026
import bsd.Rank2Cert1017
import bsd.CongruentPoints1025
import bsd.Rank2Cert1016
import bsd.CongruentPoints1024
import bsd.Rank2Cert1015
import bsd.CongruentPoints1023
import bsd.Rank2Cert1014
import bsd.CongruentPoints1022
import bsd.Rank2Cert1013
import bsd.CongruentPoints1021
import bsd.Rank2Cert1012
import bsd.CongruentPoints1020
import bsd.Rank2Cert1011
import bsd.CongruentPoints1019
import bsd.Rank2Cert1010
import bsd.CongruentPoints1018
import bsd.Rank2Cert1009
import bsd.CongruentPoints1017
import bsd.Rank2Cert1008
import bsd.CongruentPoints1016
import bsd.Rank2Cert1007
import bsd.CongruentPoints1015
import bsd.Rank2Cert1006
import bsd.CongruentPoints1014
import bsd.Rank2Cert1005
import bsd.CongruentPoints1013
import bsd.Rank2Cert1004
import bsd.CongruentPoints1012
import bsd.Rank2Cert1003
import bsd.CongruentPoints1011
import bsd.Rank2Cert1002
import bsd.CongruentPoints1010
import bsd.Rank2Cert1001
import bsd.CongruentPoints1009
import bsd.Rank2Cert1000
import bsd.CongruentPoints1008
import bsd.Rank2Cert999
import bsd.CongruentPoints1007
import bsd.Rank2Cert998
import bsd.CongruentPoints1006
import bsd.Rank2Cert997
import bsd.CongruentPoints1005
import bsd.Rank2Cert996
import bsd.CongruentPoints1004
import bsd.Rank2Cert995
import bsd.CongruentPoints1003
import bsd.Rank2Cert994
import bsd.CongruentPoints1002
import bsd.Rank2Cert993
import bsd.CongruentPoints1001
import bsd.Rank2Cert992
import bsd.CongruentPoints1000
import bsd.Rank2Cert991
import bsd.CongruentPoints999
import bsd.Rank2Cert990
import bsd.CongruentPoints998
import bsd.Rank2Cert989
import bsd.CongruentPoints997
import bsd.Rank2Cert988
import bsd.CongruentPoints996
import bsd.Rank2Cert987
import bsd.CongruentPoints995
import bsd.Rank2Cert986
import bsd.CongruentPoints994
import bsd.Rank2Cert985
import bsd.CongruentPoints993
import bsd.Rank2Cert984
import bsd.CongruentPoints992
import bsd.Rank2Cert983
import bsd.CongruentPoints991
import bsd.Rank2Cert982
import bsd.CongruentPoints990
import bsd.Rank2Cert981
import bsd.CongruentPoints989
import bsd.Rank2Cert980
import bsd.CongruentPoints988
import bsd.Rank2Cert979
import bsd.CongruentPoints987
import bsd.Rank2Cert978
import bsd.CongruentPoints986
import bsd.Rank2Cert977
import bsd.CongruentPoints985
import bsd.Rank2Cert976
import bsd.CongruentPoints984
import bsd.Rank2Cert975
import bsd.CongruentPoints983
import bsd.Rank2Cert974
import bsd.CongruentPoints982
import bsd.Rank2Cert973
import bsd.CongruentPoints981
import bsd.Rank2Cert972
import bsd.CongruentPoints980
import bsd.Rank2Cert971
import bsd.CongruentPoints979
import bsd.Rank2Cert970
import bsd.CongruentPoints978
import bsd.Rank2Cert969
import bsd.CongruentPoints977
import bsd.Rank2Cert968
import bsd.CongruentPoints976
import bsd.Rank2Cert967
import bsd.CongruentPoints975
import bsd.Rank2Cert966
import bsd.CongruentPoints974
import bsd.Rank2Cert965
import bsd.CongruentPoints973
import bsd.Rank2Cert964
import bsd.CongruentPoints972
import bsd.Rank2Cert963
import bsd.CongruentPoints971
import bsd.Rank2Cert962
import bsd.CongruentPoints970
import bsd.Rank2Cert961
import bsd.CongruentPoints969
import bsd.Rank2Cert960
import bsd.CongruentPoints968
import bsd.Rank2Cert959
import bsd.CongruentPoints967
import bsd.Rank2Cert958
import bsd.CongruentPoints966
import bsd.Rank2Cert957
import bsd.CongruentPoints965
import bsd.Rank2Cert956
import bsd.CongruentPoints964
import bsd.Rank2Cert955
import bsd.CongruentPoints963
import bsd.Rank2Cert954
import bsd.CongruentPoints962
import bsd.Rank2Cert953
import bsd.CongruentPoints961
import bsd.Rank2Cert952
import bsd.CongruentPoints960
import bsd.Rank2Cert951
import bsd.CongruentPoints959
import bsd.Rank2Cert950
import bsd.CongruentPoints958
import bsd.Rank2Cert949
import bsd.CongruentPoints957
import bsd.Rank2Cert948
import bsd.CongruentPoints956
import bsd.Rank2Cert947
import bsd.CongruentPoints955
import bsd.Rank2Cert946
import bsd.CongruentPoints954
import bsd.Rank2Cert945
import bsd.CongruentPoints953
import bsd.Rank2Cert944
import bsd.CongruentPoints952
import bsd.Rank2Cert943
import bsd.CongruentPoints951
import bsd.Rank2Cert942
import bsd.CongruentPoints950
import bsd.Rank2Cert941
import bsd.CongruentPoints949
import bsd.Rank2Cert940
import bsd.CongruentPoints948
import bsd.Rank2Cert939
import bsd.CongruentPoints947
import bsd.Rank2Cert938
import bsd.CongruentPoints946
import bsd.Rank2Cert937
import bsd.CongruentPoints945
import bsd.Rank2Cert936
import bsd.CongruentPoints944
import bsd.Rank2Cert935
import bsd.CongruentPoints943
import bsd.Rank2Cert934
import bsd.CongruentPoints942
import bsd.Rank2Cert933
import bsd.CongruentPoints941
import bsd.Rank2Cert932
import bsd.CongruentPoints940
import bsd.Rank2Cert931
import bsd.CongruentPoints939
import bsd.Rank2Cert930
import bsd.CongruentPoints938
import bsd.Rank2Cert929
import bsd.CongruentPoints937
import bsd.Rank2Cert928
import bsd.CongruentPoints936
import bsd.Rank2Cert927
import bsd.CongruentPoints935
import bsd.Rank2Cert926
import bsd.CongruentPoints934
import bsd.Rank2Cert925
import bsd.CongruentPoints933
import bsd.Rank2Cert924
import bsd.CongruentPoints932
import bsd.Rank2Cert923
import bsd.CongruentPoints931
import bsd.Rank2Cert922
import bsd.CongruentPoints930
import bsd.Rank2Cert921
import bsd.CongruentPoints929
import bsd.Rank2Cert920
import bsd.CongruentPoints928
import bsd.Rank2Cert919
import bsd.CongruentPoints927
import bsd.Rank2Cert918
import bsd.CongruentPoints926
import bsd.Rank2Cert917
import bsd.CongruentPoints925
import bsd.Rank2Cert916
import bsd.CongruentPoints924
import bsd.Rank2Cert915
import bsd.CongruentPoints923
import bsd.Rank2Cert914
import bsd.CongruentPoints922
import bsd.Rank2Cert913
import bsd.CongruentPoints921
import bsd.Rank2Cert912
import bsd.CongruentPoints920
import bsd.Rank2Cert911
import bsd.CongruentPoints919
import bsd.Rank2Cert910
import bsd.CongruentPoints918
import bsd.Rank2Cert909
import bsd.CongruentPoints917
import bsd.Rank2Cert908
import bsd.CongruentPoints916
import bsd.Rank2Cert907
import bsd.CongruentPoints915
import bsd.Rank2Cert906
import bsd.CongruentPoints914
import bsd.Rank2Cert905
import bsd.CongruentPoints913
import bsd.Rank2Cert904
import bsd.CongruentPoints912
import bsd.Rank2Cert903
import bsd.CongruentPoints911
import bsd.Rank2Cert902
import bsd.CongruentPoints910
import bsd.Rank2Cert901
import bsd.CongruentPoints909
import bsd.Rank2Cert900
import bsd.CongruentPoints908
import bsd.Rank2Cert899
import bsd.CongruentPoints907
import bsd.Rank2Cert898
import bsd.CongruentPoints906
import bsd.Rank2Cert897
import bsd.CongruentPoints905
import bsd.Rank2Cert896
import bsd.CongruentPoints904
import bsd.Rank2Cert895
import bsd.CongruentPoints903
import bsd.Rank2Cert894
import bsd.CongruentPoints902
import bsd.Rank2Cert893
import bsd.CongruentPoints901
import bsd.Rank2Cert892
import bsd.CongruentPoints900
import bsd.Rank2Cert891
import bsd.CongruentPoints899
import bsd.Rank2Cert890
import bsd.CongruentPoints898
import bsd.Rank2Cert889
import bsd.CongruentPoints897
import bsd.Rank2Cert888
import bsd.CongruentPoints896
import bsd.Rank2Cert887
import bsd.CongruentPoints895
import bsd.Rank2Cert886
import bsd.CongruentPoints894
import bsd.Rank2Cert885
import bsd.CongruentPoints893
import bsd.Rank2Cert884
import bsd.CongruentPoints892
import bsd.Rank2Cert883
import bsd.CongruentPoints891
import bsd.Rank2Cert882
import bsd.CongruentPoints890
import bsd.Rank2Cert881
import bsd.CongruentPoints889
import bsd.Rank2Cert880
import bsd.CongruentPoints888
import bsd.Rank2Cert879
import bsd.CongruentPoints887
import bsd.Rank2Cert878
import bsd.CongruentPoints886
import bsd.Rank2Cert877
import bsd.CongruentPoints885
import bsd.Rank2Cert876
import bsd.CongruentPoints884
import bsd.Rank2Cert875
import bsd.CongruentPoints883
import bsd.Rank2Cert874
import bsd.CongruentPoints882
import bsd.Rank2Cert873
import bsd.CongruentPoints881
import bsd.Rank2Cert872
import bsd.CongruentPoints880
import bsd.Rank2Cert871
import bsd.CongruentPoints879
import bsd.Rank2Cert870
import bsd.CongruentPoints878
import bsd.Rank2Cert869
import bsd.CongruentPoints877
import bsd.Rank2Cert868
import bsd.CongruentPoints876
import bsd.Rank2Cert867
import bsd.CongruentPoints875
import bsd.Rank2Cert866
import bsd.CongruentPoints874
import bsd.Rank2Cert865
import bsd.CongruentPoints873
import bsd.Rank2Cert864
import bsd.CongruentPoints872
import bsd.Rank2Cert863
import bsd.CongruentPoints871
import bsd.Rank2Cert862
import bsd.CongruentPoints870
import bsd.Rank2Cert861
import bsd.CongruentPoints869
import bsd.Rank2Cert860
import bsd.CongruentPoints868
import bsd.Rank2Cert859
import bsd.CongruentPoints867
import bsd.Rank2Cert858
import bsd.CongruentPoints866
import bsd.Rank2Cert857
import bsd.CongruentPoints865
import bsd.Rank2Cert856
import bsd.CongruentPoints864
import bsd.Rank2Cert855
import bsd.CongruentPoints863
import bsd.Rank2Cert854
import bsd.CongruentPoints862
import bsd.Rank2Cert853
import bsd.CongruentPoints861
import bsd.Rank2Cert852
import bsd.CongruentPoints860
import bsd.Rank2Cert851
import bsd.CongruentPoints859
import bsd.Rank2Cert850
import bsd.CongruentPoints858
import bsd.Rank2Cert849
import bsd.CongruentPoints857
import bsd.Rank2Cert848
import bsd.CongruentPoints856
import bsd.Rank2Cert847
import bsd.CongruentPoints855
import bsd.Rank2Cert846
import bsd.CongruentPoints854
import bsd.Rank2Cert845
import bsd.CongruentPoints853
import bsd.Rank2Cert844
import bsd.CongruentPoints852
import bsd.Rank2Cert843
import bsd.CongruentPoints851
import bsd.Rank2Cert842
import bsd.CongruentPoints850
import bsd.Rank2Cert841
import bsd.CongruentPoints849
import bsd.Rank2Cert840
import bsd.CongruentPoints848
import bsd.Rank2Cert839
import bsd.CongruentPoints847
import bsd.Rank2Cert838
import bsd.CongruentPoints846
import bsd.Rank2Cert837
import bsd.CongruentPoints842
import bsd.Rank2Cert833
import bsd.CongruentPoints845
import bsd.Rank2Cert836
import bsd.CongruentPoints844
import bsd.Rank2Cert835
import bsd.CongruentPoints843
import bsd.Rank2Cert834
import bsd.CongruentPoints841
import bsd.Rank2Cert832
import bsd.CongruentPoints840
import bsd.Rank2Cert831
import bsd.CongruentPoints839
import bsd.Rank2Cert830
import bsd.CongruentPoints838
import bsd.Rank2Cert829
import bsd.CongruentPoints837
import bsd.Rank2Cert828
import bsd.CongruentPoints836
import bsd.Rank2Cert827
import bsd.CongruentPoints835
import bsd.Rank2Cert826
import bsd.CongruentPoints834
import bsd.Rank2Cert825
import bsd.CongruentPoints833
import bsd.Rank2Cert824
import bsd.CongruentPoints832
import bsd.Rank2Cert823
import bsd.CongruentPoints831
import bsd.Rank2Cert822
import bsd.CongruentPoints830
import bsd.Rank2Cert821
import bsd.CongruentPoints829
import bsd.Rank2Cert820
import bsd.CongruentPoints828
import bsd.Rank2Cert819
import bsd.CongruentPoints827
import bsd.Rank2Cert818
import bsd.CongruentPoints826
import bsd.Rank2Cert817
import bsd.CongruentPoints825
import bsd.Rank2Cert816
import bsd.CongruentPoints824
import bsd.Rank2Cert815
import bsd.CongruentPoints823
import bsd.Rank2Cert814
import bsd.CongruentPoints822
import bsd.Rank2Cert813
import bsd.CongruentPoints821
import bsd.Rank2Cert812
import bsd.CongruentPoints820
import bsd.Rank2Cert811
import bsd.CongruentPoints819
import bsd.Rank2Cert810
import bsd.CongruentPoints818
import bsd.Rank2Cert809
import bsd.CongruentPoints817
import bsd.Rank2Cert808
import bsd.CongruentPoints816
import bsd.Rank2Cert807
import bsd.CongruentPoints815
import bsd.Rank2Cert806
import bsd.CongruentPoints814
import bsd.Rank2Cert805
import bsd.CongruentPoints806
import bsd.Rank2Cert797
import bsd.CongruentPoints813
import bsd.Rank2Cert804
import bsd.CongruentPoints812
import bsd.Rank2Cert803
import bsd.CongruentPoints811
import bsd.Rank2Cert802
import bsd.CongruentPoints810
import bsd.Rank2Cert801
import bsd.CongruentPoints809
import bsd.Rank2Cert800
import bsd.CongruentPoints808
import bsd.Rank2Cert799
import bsd.CongruentPoints807
import bsd.Rank2Cert798

namespace CongruentTriangle2
open CongruentTriangle

theorem cert807 : CongruentPoints807.pts.all certRow = true := rfl
theorem cert_r2zzzzzr : Rank2Cert798.rows.all certR2 = true := rfl
theorem cert808 : CongruentPoints808.pts.all certRow = true := rfl
theorem cert_r2zzzzzs : Rank2Cert799.rows.all certR2 = true := rfl
theorem cert809 : CongruentPoints809.pts.all certRow = true := rfl
theorem cert_r2zzzzzt : Rank2Cert800.rows.all certR2 = true := rfl
theorem cert810 : CongruentPoints810.pts.all certRow = true := rfl
theorem cert_r2zzzzzu : Rank2Cert801.rows.all certR2 = true := rfl
theorem cert811 : CongruentPoints811.pts.all certRow = true := rfl
theorem cert_r2zzzzzv : Rank2Cert802.rows.all certR2 = true := rfl
theorem cert812 : CongruentPoints812.pts.all certRow = true := rfl
theorem cert_r2zzzzzw : Rank2Cert803.rows.all certR2 = true := rfl
theorem cert813 : CongruentPoints813.pts.all certRow = true := rfl
theorem cert_r2zzzzzx : Rank2Cert804.rows.all certR2 = true := rfl
theorem cert806 : CongruentPoints806.pts.all certRow = true := rfl
theorem cert_r2zzzzzq : Rank2Cert797.rows.all certR2 = true := rfl
theorem cert814 : CongruentPoints814.pts.all certRow = true := rfl
theorem cert_r2zzzzzy : Rank2Cert805.rows.all certR2 = true := rfl
theorem cert815 : CongruentPoints815.pts.all certRow = true := rfl
theorem cert_r2zzzzzz : Rank2Cert806.rows.all certR2 = true := rfl
theorem cert816 : CongruentPoints816.pts.all certRow = true := rfl
theorem cert_r2zzzzzza : Rank2Cert807.rows.all certR2 = true := rfl
theorem cert817 : CongruentPoints817.pts.all certRow = true := rfl
theorem cert_r2zzzzzzb : Rank2Cert808.rows.all certR2 = true := rfl
theorem cert818 : CongruentPoints818.pts.all certRow = true := rfl
theorem cert_r2zzzzzzc : Rank2Cert809.rows.all certR2 = true := rfl
theorem cert819 : CongruentPoints819.pts.all certRow = true := rfl
theorem cert_r2zzzzzzd : Rank2Cert810.rows.all certR2 = true := rfl
theorem cert820 : CongruentPoints820.pts.all certRow = true := rfl
theorem cert_r2zzzzzze : Rank2Cert811.rows.all certR2 = true := rfl
theorem cert821 : CongruentPoints821.pts.all certRow = true := rfl
theorem cert_r2zzzzzzf : Rank2Cert812.rows.all certR2 = true := rfl
theorem cert822 : CongruentPoints822.pts.all certRow = true := rfl
theorem cert_r2zzzzzzg : Rank2Cert813.rows.all certR2 = true := rfl
theorem cert823 : CongruentPoints823.pts.all certRow = true := rfl
theorem cert_r2zzzzzzh : Rank2Cert814.rows.all certR2 = true := rfl
theorem cert824 : CongruentPoints824.pts.all certRow = true := rfl
theorem cert_r2zzzzzzi : Rank2Cert815.rows.all certR2 = true := rfl
theorem cert825 : CongruentPoints825.pts.all certRow = true := rfl
theorem cert_r2zzzzzzj : Rank2Cert816.rows.all certR2 = true := rfl
theorem cert826 : CongruentPoints826.pts.all certRow = true := rfl
theorem cert_r2zzzzzzk : Rank2Cert817.rows.all certR2 = true := rfl
theorem cert827 : CongruentPoints827.pts.all certRow = true := rfl
theorem cert_r2zzzzzzl : Rank2Cert818.rows.all certR2 = true := rfl
theorem cert828 : CongruentPoints828.pts.all certRow = true := rfl
theorem cert_r2zzzzzzm : Rank2Cert819.rows.all certR2 = true := rfl
theorem cert829 : CongruentPoints829.pts.all certRow = true := rfl
theorem cert_r2zzzzzzn : Rank2Cert820.rows.all certR2 = true := rfl
theorem cert830 : CongruentPoints830.pts.all certRow = true := rfl
theorem cert_r2zzzzzzo : Rank2Cert821.rows.all certR2 = true := rfl
theorem cert831 : CongruentPoints831.pts.all certRow = true := rfl
theorem cert_r2zzzzzzp : Rank2Cert822.rows.all certR2 = true := rfl
theorem cert832 : CongruentPoints832.pts.all certRow = true := rfl
theorem cert_r2zzzzzzq : Rank2Cert823.rows.all certR2 = true := rfl
theorem cert833 : CongruentPoints833.pts.all certRow = true := rfl
theorem cert_r2zzzzzzr : Rank2Cert824.rows.all certR2 = true := rfl
theorem cert834 : CongruentPoints834.pts.all certRow = true := rfl
theorem cert_r2zzzzzzs : Rank2Cert825.rows.all certR2 = true := rfl
theorem cert835 : CongruentPoints835.pts.all certRow = true := rfl
theorem cert_r2zzzzzzt : Rank2Cert826.rows.all certR2 = true := rfl
theorem congruent807 : ∀ x, x ∈ CongruentPoints807.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints807.pts cert807
theorem congruent_rank2zzzzzr : ∀ x, x ∈ Rank2Cert798.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert798.rows cert_r2zzzzzr
theorem congruent808 : ∀ x, x ∈ CongruentPoints808.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints808.pts cert808
theorem congruent_rank2zzzzzs : ∀ x, x ∈ Rank2Cert799.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert799.rows cert_r2zzzzzs
theorem congruent809 : ∀ x, x ∈ CongruentPoints809.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints809.pts cert809
theorem congruent_rank2zzzzzt : ∀ x, x ∈ Rank2Cert800.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert800.rows cert_r2zzzzzt
theorem congruent810 : ∀ x, x ∈ CongruentPoints810.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints810.pts cert810
theorem congruent_rank2zzzzzu : ∀ x, x ∈ Rank2Cert801.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert801.rows cert_r2zzzzzu
theorem congruent811 : ∀ x, x ∈ CongruentPoints811.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints811.pts cert811
theorem congruent_rank2zzzzzv : ∀ x, x ∈ Rank2Cert802.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert802.rows cert_r2zzzzzv
theorem congruent812 : ∀ x, x ∈ CongruentPoints812.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints812.pts cert812
theorem congruent_rank2zzzzzw : ∀ x, x ∈ Rank2Cert803.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert803.rows cert_r2zzzzzw
theorem congruent813 : ∀ x, x ∈ CongruentPoints813.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints813.pts cert813
theorem congruent_rank2zzzzzx : ∀ x, x ∈ Rank2Cert804.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert804.rows cert_r2zzzzzx
theorem congruent806 : ∀ x, x ∈ CongruentPoints806.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints806.pts cert806
theorem congruent_rank2zzzzzq : ∀ x, x ∈ Rank2Cert797.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert797.rows cert_r2zzzzzq
theorem congruent814 : ∀ x, x ∈ CongruentPoints814.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints814.pts cert814
theorem congruent_rank2zzzzzy : ∀ x, x ∈ Rank2Cert805.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert805.rows cert_r2zzzzzy
theorem congruent815 : ∀ x, x ∈ CongruentPoints815.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints815.pts cert815
theorem congruent_rank2zzzzzz : ∀ x, x ∈ Rank2Cert806.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert806.rows cert_r2zzzzzz
theorem congruent816 : ∀ x, x ∈ CongruentPoints816.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints816.pts cert816
theorem congruent_rank2zzzzzza : ∀ x, x ∈ Rank2Cert807.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert807.rows cert_r2zzzzzza
theorem congruent817 : ∀ x, x ∈ CongruentPoints817.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints817.pts cert817
theorem congruent_rank2zzzzzzb : ∀ x, x ∈ Rank2Cert808.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert808.rows cert_r2zzzzzzb
theorem congruent818 : ∀ x, x ∈ CongruentPoints818.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints818.pts cert818
theorem congruent_rank2zzzzzzc : ∀ x, x ∈ Rank2Cert809.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert809.rows cert_r2zzzzzzc
theorem congruent819 : ∀ x, x ∈ CongruentPoints819.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints819.pts cert819
theorem congruent_rank2zzzzzzd : ∀ x, x ∈ Rank2Cert810.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert810.rows cert_r2zzzzzzd
theorem congruent820 : ∀ x, x ∈ CongruentPoints820.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints820.pts cert820
theorem congruent_rank2zzzzzze : ∀ x, x ∈ Rank2Cert811.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert811.rows cert_r2zzzzzze
theorem congruent821 : ∀ x, x ∈ CongruentPoints821.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints821.pts cert821
theorem congruent_rank2zzzzzzf : ∀ x, x ∈ Rank2Cert812.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert812.rows cert_r2zzzzzzf
theorem congruent822 : ∀ x, x ∈ CongruentPoints822.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints822.pts cert822
theorem congruent_rank2zzzzzzg : ∀ x, x ∈ Rank2Cert813.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert813.rows cert_r2zzzzzzg
theorem congruent823 : ∀ x, x ∈ CongruentPoints823.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints823.pts cert823
theorem congruent_rank2zzzzzzh : ∀ x, x ∈ Rank2Cert814.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert814.rows cert_r2zzzzzzh
theorem congruent824 : ∀ x, x ∈ CongruentPoints824.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints824.pts cert824
theorem congruent_rank2zzzzzzi : ∀ x, x ∈ Rank2Cert815.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert815.rows cert_r2zzzzzzi
theorem congruent825 : ∀ x, x ∈ CongruentPoints825.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints825.pts cert825
theorem congruent_rank2zzzzzzj : ∀ x, x ∈ Rank2Cert816.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert816.rows cert_r2zzzzzzj
theorem congruent826 : ∀ x, x ∈ CongruentPoints826.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints826.pts cert826
theorem congruent_rank2zzzzzzk : ∀ x, x ∈ Rank2Cert817.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert817.rows cert_r2zzzzzzk
theorem congruent827 : ∀ x, x ∈ CongruentPoints827.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints827.pts cert827
theorem congruent_rank2zzzzzzl : ∀ x, x ∈ Rank2Cert818.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert818.rows cert_r2zzzzzzl
theorem congruent828 : ∀ x, x ∈ CongruentPoints828.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints828.pts cert828
theorem congruent_rank2zzzzzzm : ∀ x, x ∈ Rank2Cert819.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert819.rows cert_r2zzzzzzm
theorem congruent829 : ∀ x, x ∈ CongruentPoints829.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints829.pts cert829
theorem congruent_rank2zzzzzzn : ∀ x, x ∈ Rank2Cert820.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert820.rows cert_r2zzzzzzn
theorem congruent830 : ∀ x, x ∈ CongruentPoints830.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints830.pts cert830
theorem congruent_rank2zzzzzzo : ∀ x, x ∈ Rank2Cert821.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert821.rows cert_r2zzzzzzo
theorem congruent831 : ∀ x, x ∈ CongruentPoints831.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints831.pts cert831
theorem congruent_rank2zzzzzzp : ∀ x, x ∈ Rank2Cert822.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert822.rows cert_r2zzzzzzp
theorem congruent832 : ∀ x, x ∈ CongruentPoints832.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints832.pts cert832
theorem congruent_rank2zzzzzzq : ∀ x, x ∈ Rank2Cert823.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert823.rows cert_r2zzzzzzq
theorem congruent833 : ∀ x, x ∈ CongruentPoints833.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints833.pts cert833
theorem congruent_rank2zzzzzzr : ∀ x, x ∈ Rank2Cert824.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert824.rows cert_r2zzzzzzr
theorem congruent834 : ∀ x, x ∈ CongruentPoints834.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints834.pts cert834
theorem congruent_rank2zzzzzzs : ∀ x, x ∈ Rank2Cert825.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert825.rows cert_r2zzzzzzs
theorem congruent835 : ∀ x, x ∈ CongruentPoints835.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints835.pts cert835
theorem congruent_rank2zzzzzzt : ∀ x, x ∈ Rank2Cert826.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert826.rows cert_r2zzzzzzt

theorem cert836 : CongruentPoints836.pts.all certRow = true := rfl
theorem cert_r2zzzzzzu : Rank2Cert827.rows.all certR2 = true := rfl
theorem congruent836 : ∀ x, x ∈ CongruentPoints836.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints836.pts cert836
theorem congruent_rank2zzzzzzu : ∀ x, x ∈ Rank2Cert827.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert827.rows cert_r2zzzzzzu

theorem cert837 : CongruentPoints837.pts.all certRow = true := rfl
theorem cert_r2zzzzzzv : Rank2Cert828.rows.all certR2 = true := rfl
theorem congruent837 : ∀ x, x ∈ CongruentPoints837.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints837.pts cert837
theorem congruent_rank2zzzzzzv : ∀ x, x ∈ Rank2Cert828.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert828.rows cert_r2zzzzzzv

theorem cert838 : CongruentPoints838.pts.all certRow = true := rfl
theorem cert_r2zzzzzzw : Rank2Cert829.rows.all certR2 = true := rfl
theorem congruent838 : ∀ x, x ∈ CongruentPoints838.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints838.pts cert838
theorem congruent_rank2zzzzzzw : ∀ x, x ∈ Rank2Cert829.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert829.rows cert_r2zzzzzzw

theorem cert839 : CongruentPoints839.pts.all certRow = true := rfl
theorem cert_r2zzzzzzx : Rank2Cert830.rows.all certR2 = true := rfl
theorem congruent839 : ∀ x, x ∈ CongruentPoints839.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints839.pts cert839
theorem congruent_rank2zzzzzzx : ∀ x, x ∈ Rank2Cert830.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert830.rows cert_r2zzzzzzx

theorem cert840 : CongruentPoints840.pts.all certRow = true := rfl
theorem cert_r2zzzzzzy : Rank2Cert831.rows.all certR2 = true := rfl
theorem congruent840 : ∀ x, x ∈ CongruentPoints840.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints840.pts cert840
theorem congruent_rank2zzzzzzy : ∀ x, x ∈ Rank2Cert831.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert831.rows cert_r2zzzzzzy

theorem cert841 : CongruentPoints841.pts.all certRow = true := rfl
theorem cert_r2zzzzzzz : Rank2Cert832.rows.all certR2 = true := rfl
theorem congruent841 : ∀ x, x ∈ CongruentPoints841.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints841.pts cert841
theorem congruent_rank2zzzzzzz : ∀ x, x ∈ Rank2Cert832.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert832.rows cert_r2zzzzzzz

theorem cert842 : CongruentPoints842.pts.all certRow = true := rfl
theorem cert_r2zzzzzzza : Rank2Cert833.rows.all certR2 = true := rfl
theorem congruent842 : ∀ x, x ∈ CongruentPoints842.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints842.pts cert842
theorem congruent_rank2zzzzzzza : ∀ x, x ∈ Rank2Cert833.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert833.rows cert_r2zzzzzzza

theorem cert843 : CongruentPoints843.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzb : Rank2Cert834.rows.all certR2 = true := rfl
theorem congruent843 : ∀ x, x ∈ CongruentPoints843.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints843.pts cert843
theorem congruent_rank2zzzzzzzb : ∀ x, x ∈ Rank2Cert834.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert834.rows cert_r2zzzzzzzb

theorem cert844 : CongruentPoints844.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzc : Rank2Cert835.rows.all certR2 = true := rfl
theorem congruent844 : ∀ x, x ∈ CongruentPoints844.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints844.pts cert844
theorem congruent_rank2zzzzzzzc : ∀ x, x ∈ Rank2Cert835.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert835.rows cert_r2zzzzzzzc

theorem cert845 : CongruentPoints845.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzd : Rank2Cert836.rows.all certR2 = true := rfl
theorem congruent845 : ∀ x, x ∈ CongruentPoints845.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints845.pts cert845
theorem congruent_rank2zzzzzzzd : ∀ x, x ∈ Rank2Cert836.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert836.rows cert_r2zzzzzzzd


theorem cert846 : CongruentPoints846.pts.all certRow = true := rfl
theorem cert_r2zzzzzzze : Rank2Cert837.rows.all certR2 = true := rfl
theorem congruent846 : ∀ x, x ∈ CongruentPoints846.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints846.pts cert846
theorem congruent_rank2zzzzzzze : ∀ x, x ∈ Rank2Cert837.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert837.rows cert_r2zzzzzzze

theorem cert847 : CongruentPoints847.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzf : Rank2Cert838.rows.all certR2 = true := rfl
theorem congruent847 : ∀ x, x ∈ CongruentPoints847.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints847.pts cert847
theorem congruent_rank2zzzzzzzf : ∀ x, x ∈ Rank2Cert838.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert838.rows cert_r2zzzzzzzf

theorem cert848 : CongruentPoints848.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzg : Rank2Cert839.rows.all certR2 = true := rfl
theorem congruent848 : ∀ x, x ∈ CongruentPoints848.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints848.pts cert848
theorem congruent_rank2zzzzzzzg : ∀ x, x ∈ Rank2Cert839.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert839.rows cert_r2zzzzzzzg

theorem cert849 : CongruentPoints849.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzh : Rank2Cert840.rows.all certR2 = true := rfl
theorem congruent849 : ∀ x, x ∈ CongruentPoints849.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints849.pts cert849
theorem congruent_rank2zzzzzzzh : ∀ x, x ∈ Rank2Cert840.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert840.rows cert_r2zzzzzzzh

theorem cert850 : CongruentPoints850.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzi : Rank2Cert841.rows.all certR2 = true := rfl
theorem congruent850 : ∀ x, x ∈ CongruentPoints850.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints850.pts cert850
theorem congruent_rank2zzzzzzzi : ∀ x, x ∈ Rank2Cert841.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert841.rows cert_r2zzzzzzzi

theorem cert851 : CongruentPoints851.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzj : Rank2Cert842.rows.all certR2 = true := rfl
theorem congruent851 : ∀ x, x ∈ CongruentPoints851.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints851.pts cert851
theorem congruent_rank2zzzzzzzj : ∀ x, x ∈ Rank2Cert842.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert842.rows cert_r2zzzzzzzj

theorem cert852 : CongruentPoints852.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzk : Rank2Cert843.rows.all certR2 = true := rfl
theorem congruent852 : ∀ x, x ∈ CongruentPoints852.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints852.pts cert852
theorem congruent_rank2zzzzzzzk : ∀ x, x ∈ Rank2Cert843.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert843.rows cert_r2zzzzzzzk

theorem cert853 : CongruentPoints853.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzl : Rank2Cert844.rows.all certR2 = true := rfl
theorem congruent853 : ∀ x, x ∈ CongruentPoints853.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints853.pts cert853
theorem congruent_rank2zzzzzzzl : ∀ x, x ∈ Rank2Cert844.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert844.rows cert_r2zzzzzzzl

theorem cert854 : CongruentPoints854.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzm : Rank2Cert845.rows.all certR2 = true := rfl
theorem congruent854 : ∀ x, x ∈ CongruentPoints854.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints854.pts cert854
theorem congruent_rank2zzzzzzzm : ∀ x, x ∈ Rank2Cert845.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert845.rows cert_r2zzzzzzzm

theorem cert855 : CongruentPoints855.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzn : Rank2Cert846.rows.all certR2 = true := rfl
theorem congruent855 : ∀ x, x ∈ CongruentPoints855.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints855.pts cert855
theorem congruent_rank2zzzzzzzn : ∀ x, x ∈ Rank2Cert846.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert846.rows cert_r2zzzzzzzn

theorem cert856 : CongruentPoints856.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzo : Rank2Cert847.rows.all certR2 = true := rfl
theorem congruent856 : ∀ x, x ∈ CongruentPoints856.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints856.pts cert856
theorem congruent_rank2zzzzzzzo : ∀ x, x ∈ Rank2Cert847.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert847.rows cert_r2zzzzzzzo

theorem cert857 : CongruentPoints857.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzp : Rank2Cert848.rows.all certR2 = true := rfl
theorem congruent857 : ∀ x, x ∈ CongruentPoints857.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints857.pts cert857
theorem congruent_rank2zzzzzzzp : ∀ x, x ∈ Rank2Cert848.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert848.rows cert_r2zzzzzzzp

theorem cert858 : CongruentPoints858.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzq : Rank2Cert849.rows.all certR2 = true := rfl
theorem congruent858 : ∀ x, x ∈ CongruentPoints858.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints858.pts cert858
theorem congruent_rank2zzzzzzzq : ∀ x, x ∈ Rank2Cert849.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert849.rows cert_r2zzzzzzzq

theorem cert859 : CongruentPoints859.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzr : Rank2Cert850.rows.all certR2 = true := rfl
theorem congruent859 : ∀ x, x ∈ CongruentPoints859.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints859.pts cert859
theorem congruent_rank2zzzzzzzr : ∀ x, x ∈ Rank2Cert850.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert850.rows cert_r2zzzzzzzr

theorem cert860 : CongruentPoints860.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzs : Rank2Cert851.rows.all certR2 = true := rfl
theorem congruent860 : ∀ x, x ∈ CongruentPoints860.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints860.pts cert860
theorem congruent_rank2zzzzzzzs : ∀ x, x ∈ Rank2Cert851.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert851.rows cert_r2zzzzzzzs

theorem cert861 : CongruentPoints861.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzt : Rank2Cert852.rows.all certR2 = true := rfl
theorem congruent861 : ∀ x, x ∈ CongruentPoints861.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints861.pts cert861
theorem congruent_rank2zzzzzzzt : ∀ x, x ∈ Rank2Cert852.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert852.rows cert_r2zzzzzzzt

theorem cert862 : CongruentPoints862.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzu : Rank2Cert853.rows.all certR2 = true := rfl
theorem congruent862 : ∀ x, x ∈ CongruentPoints862.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints862.pts cert862
theorem congruent_rank2zzzzzzzu : ∀ x, x ∈ Rank2Cert853.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert853.rows cert_r2zzzzzzzu

theorem cert863 : CongruentPoints863.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzv : Rank2Cert854.rows.all certR2 = true := rfl
theorem congruent863 : ∀ x, x ∈ CongruentPoints863.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints863.pts cert863
theorem congruent_rank2zzzzzzzv : ∀ x, x ∈ Rank2Cert854.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert854.rows cert_r2zzzzzzzv

theorem cert864 : CongruentPoints864.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzw : Rank2Cert855.rows.all certR2 = true := rfl
theorem congruent864 : ∀ x, x ∈ CongruentPoints864.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints864.pts cert864
theorem congruent_rank2zzzzzzzw : ∀ x, x ∈ Rank2Cert855.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert855.rows cert_r2zzzzzzzw

theorem cert865 : CongruentPoints865.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzx : Rank2Cert856.rows.all certR2 = true := rfl
theorem congruent865 : ∀ x, x ∈ CongruentPoints865.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints865.pts cert865
theorem congruent_rank2zzzzzzzx : ∀ x, x ∈ Rank2Cert856.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert856.rows cert_r2zzzzzzzx

theorem cert866 : CongruentPoints866.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzy : Rank2Cert857.rows.all certR2 = true := rfl
theorem congruent866 : ∀ x, x ∈ CongruentPoints866.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints866.pts cert866
theorem congruent_rank2zzzzzzzy : ∀ x, x ∈ Rank2Cert857.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert857.rows cert_r2zzzzzzzy

theorem cert867 : CongruentPoints867.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzz : Rank2Cert858.rows.all certR2 = true := rfl
theorem congruent867 : ∀ x, x ∈ CongruentPoints867.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints867.pts cert867
theorem congruent_rank2zzzzzzzz : ∀ x, x ∈ Rank2Cert858.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert858.rows cert_r2zzzzzzzz

theorem cert868 : CongruentPoints868.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzza : Rank2Cert859.rows.all certR2 = true := rfl
theorem congruent868 : ∀ x, x ∈ CongruentPoints868.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints868.pts cert868
theorem congruent_rank2zzzzzzzza : ∀ x, x ∈ Rank2Cert859.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert859.rows cert_r2zzzzzzzza

theorem cert869 : CongruentPoints869.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzb : Rank2Cert860.rows.all certR2 = true := rfl
theorem congruent869 : ∀ x, x ∈ CongruentPoints869.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints869.pts cert869
theorem congruent_rank2zzzzzzzzb : ∀ x, x ∈ Rank2Cert860.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert860.rows cert_r2zzzzzzzzb

theorem cert870 : CongruentPoints870.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzc : Rank2Cert861.rows.all certR2 = true := rfl
theorem congruent870 : ∀ x, x ∈ CongruentPoints870.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints870.pts cert870
theorem congruent_rank2zzzzzzzzc : ∀ x, x ∈ Rank2Cert861.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert861.rows cert_r2zzzzzzzzc

theorem cert871 : CongruentPoints871.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzd : Rank2Cert862.rows.all certR2 = true := rfl
theorem congruent871 : ∀ x, x ∈ CongruentPoints871.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints871.pts cert871
theorem congruent_rank2zzzzzzzzd : ∀ x, x ∈ Rank2Cert862.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert862.rows cert_r2zzzzzzzzd

theorem cert872 : CongruentPoints872.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzze : Rank2Cert863.rows.all certR2 = true := rfl
theorem congruent872 : ∀ x, x ∈ CongruentPoints872.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints872.pts cert872
theorem congruent_rank2zzzzzzzze : ∀ x, x ∈ Rank2Cert863.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert863.rows cert_r2zzzzzzzze

theorem cert873 : CongruentPoints873.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzf : Rank2Cert864.rows.all certR2 = true := rfl
theorem congruent873 : ∀ x, x ∈ CongruentPoints873.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints873.pts cert873
theorem congruent_rank2zzzzzzzzf : ∀ x, x ∈ Rank2Cert864.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert864.rows cert_r2zzzzzzzzf

theorem cert874 : CongruentPoints874.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzg : Rank2Cert865.rows.all certR2 = true := rfl
theorem congruent874 : ∀ x, x ∈ CongruentPoints874.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints874.pts cert874
theorem congruent_rank2zzzzzzzzg : ∀ x, x ∈ Rank2Cert865.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert865.rows cert_r2zzzzzzzzg

theorem cert875 : CongruentPoints875.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzh : Rank2Cert866.rows.all certR2 = true := rfl
theorem congruent875 : ∀ x, x ∈ CongruentPoints875.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints875.pts cert875
theorem congruent_rank2zzzzzzzzh : ∀ x, x ∈ Rank2Cert866.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert866.rows cert_r2zzzzzzzzh

theorem cert876 : CongruentPoints876.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzi : Rank2Cert867.rows.all certR2 = true := rfl
theorem congruent876 : ∀ x, x ∈ CongruentPoints876.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints876.pts cert876
theorem congruent_rank2zzzzzzzzi : ∀ x, x ∈ Rank2Cert867.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert867.rows cert_r2zzzzzzzzi

theorem cert877 : CongruentPoints877.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzj : Rank2Cert868.rows.all certR2 = true := rfl
theorem congruent877 : ∀ x, x ∈ CongruentPoints877.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints877.pts cert877
theorem congruent_rank2zzzzzzzzj : ∀ x, x ∈ Rank2Cert868.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert868.rows cert_r2zzzzzzzzj

theorem cert878 : CongruentPoints878.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzk : Rank2Cert869.rows.all certR2 = true := rfl
theorem congruent878 : ∀ x, x ∈ CongruentPoints878.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints878.pts cert878
theorem congruent_rank2zzzzzzzzk : ∀ x, x ∈ Rank2Cert869.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert869.rows cert_r2zzzzzzzzk

theorem cert879 : CongruentPoints879.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzl : Rank2Cert870.rows.all certR2 = true := rfl
theorem congruent879 : ∀ x, x ∈ CongruentPoints879.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints879.pts cert879
theorem congruent_rank2zzzzzzzzl : ∀ x, x ∈ Rank2Cert870.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert870.rows cert_r2zzzzzzzzl

theorem cert880 : CongruentPoints880.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzm : Rank2Cert871.rows.all certR2 = true := rfl
theorem congruent880 : ∀ x, x ∈ CongruentPoints880.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints880.pts cert880
theorem congruent_rank2zzzzzzzzm : ∀ x, x ∈ Rank2Cert871.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert871.rows cert_r2zzzzzzzzm

theorem cert881 : CongruentPoints881.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzn : Rank2Cert872.rows.all certR2 = true := rfl
theorem congruent881 : ∀ x, x ∈ CongruentPoints881.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints881.pts cert881
theorem congruent_rank2zzzzzzzzn : ∀ x, x ∈ Rank2Cert872.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert872.rows cert_r2zzzzzzzzn

theorem cert882 : CongruentPoints882.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzo : Rank2Cert873.rows.all certR2 = true := rfl
theorem congruent882 : ∀ x, x ∈ CongruentPoints882.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints882.pts cert882
theorem congruent_rank2zzzzzzzzo : ∀ x, x ∈ Rank2Cert873.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert873.rows cert_r2zzzzzzzzo

theorem cert883 : CongruentPoints883.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzp : Rank2Cert874.rows.all certR2 = true := rfl
theorem congruent883 : ∀ x, x ∈ CongruentPoints883.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints883.pts cert883
theorem congruent_rank2zzzzzzzzp : ∀ x, x ∈ Rank2Cert874.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert874.rows cert_r2zzzzzzzzp

theorem cert884 : CongruentPoints884.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzq : Rank2Cert875.rows.all certR2 = true := rfl
theorem congruent884 : ∀ x, x ∈ CongruentPoints884.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints884.pts cert884
theorem congruent_rank2zzzzzzzzq : ∀ x, x ∈ Rank2Cert875.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert875.rows cert_r2zzzzzzzzq

theorem cert885 : CongruentPoints885.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzr : Rank2Cert876.rows.all certR2 = true := rfl
theorem congruent885 : ∀ x, x ∈ CongruentPoints885.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints885.pts cert885
theorem congruent_rank2zzzzzzzzr : ∀ x, x ∈ Rank2Cert876.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert876.rows cert_r2zzzzzzzzr

theorem cert886 : CongruentPoints886.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzs : Rank2Cert877.rows.all certR2 = true := rfl
theorem congruent886 : ∀ x, x ∈ CongruentPoints886.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints886.pts cert886
theorem congruent_rank2zzzzzzzzs : ∀ x, x ∈ Rank2Cert877.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert877.rows cert_r2zzzzzzzzs

theorem cert887 : CongruentPoints887.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzt : Rank2Cert878.rows.all certR2 = true := rfl
theorem congruent887 : ∀ x, x ∈ CongruentPoints887.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints887.pts cert887
theorem congruent_rank2zzzzzzzzt : ∀ x, x ∈ Rank2Cert878.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert878.rows cert_r2zzzzzzzzt

theorem cert888 : CongruentPoints888.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzu : Rank2Cert879.rows.all certR2 = true := rfl
theorem congruent888 : ∀ x, x ∈ CongruentPoints888.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints888.pts cert888
theorem congruent_rank2zzzzzzzzu : ∀ x, x ∈ Rank2Cert879.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert879.rows cert_r2zzzzzzzzu

theorem cert889 : CongruentPoints889.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzv : Rank2Cert880.rows.all certR2 = true := rfl
theorem congruent889 : ∀ x, x ∈ CongruentPoints889.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints889.pts cert889
theorem congruent_rank2zzzzzzzzv : ∀ x, x ∈ Rank2Cert880.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert880.rows cert_r2zzzzzzzzv

theorem cert890 : CongruentPoints890.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzw : Rank2Cert881.rows.all certR2 = true := rfl
theorem congruent890 : ∀ x, x ∈ CongruentPoints890.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints890.pts cert890
theorem congruent_rank2zzzzzzzzw : ∀ x, x ∈ Rank2Cert881.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert881.rows cert_r2zzzzzzzzw

theorem cert891 : CongruentPoints891.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzx : Rank2Cert882.rows.all certR2 = true := rfl
theorem congruent891 : ∀ x, x ∈ CongruentPoints891.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints891.pts cert891
theorem congruent_rank2zzzzzzzzx : ∀ x, x ∈ Rank2Cert882.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert882.rows cert_r2zzzzzzzzx

theorem cert892 : CongruentPoints892.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzy : Rank2Cert883.rows.all certR2 = true := rfl
theorem congruent892 : ∀ x, x ∈ CongruentPoints892.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints892.pts cert892
theorem congruent_rank2zzzzzzzzy : ∀ x, x ∈ Rank2Cert883.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert883.rows cert_r2zzzzzzzzy

theorem cert893 : CongruentPoints893.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzz : Rank2Cert884.rows.all certR2 = true := rfl
theorem congruent893 : ∀ x, x ∈ CongruentPoints893.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints893.pts cert893
theorem congruent_rank2zzzzzzzzz : ∀ x, x ∈ Rank2Cert884.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert884.rows cert_r2zzzzzzzzz

theorem cert894 : CongruentPoints894.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzza : Rank2Cert885.rows.all certR2 = true := rfl
theorem congruent894 : ∀ x, x ∈ CongruentPoints894.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints894.pts cert894
theorem congruent_rank2zzzzzzzzza : ∀ x, x ∈ Rank2Cert885.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert885.rows cert_r2zzzzzzzzza

theorem cert895 : CongruentPoints895.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzb : Rank2Cert886.rows.all certR2 = true := rfl
theorem congruent895 : ∀ x, x ∈ CongruentPoints895.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints895.pts cert895
theorem congruent_rank2zzzzzzzzzb : ∀ x, x ∈ Rank2Cert886.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert886.rows cert_r2zzzzzzzzzb

theorem cert896 : CongruentPoints896.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzc : Rank2Cert887.rows.all certR2 = true := rfl
theorem congruent896 : ∀ x, x ∈ CongruentPoints896.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints896.pts cert896
theorem congruent_rank2zzzzzzzzzc : ∀ x, x ∈ Rank2Cert887.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert887.rows cert_r2zzzzzzzzzc

theorem cert897 : CongruentPoints897.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzd : Rank2Cert888.rows.all certR2 = true := rfl
theorem congruent897 : ∀ x, x ∈ CongruentPoints897.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints897.pts cert897
theorem congruent_rank2zzzzzzzzzd : ∀ x, x ∈ Rank2Cert888.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert888.rows cert_r2zzzzzzzzzd

theorem cert898 : CongruentPoints898.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzze : Rank2Cert889.rows.all certR2 = true := rfl
theorem congruent898 : ∀ x, x ∈ CongruentPoints898.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints898.pts cert898
theorem congruent_rank2zzzzzzzzze : ∀ x, x ∈ Rank2Cert889.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert889.rows cert_r2zzzzzzzzze

theorem cert899 : CongruentPoints899.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzf : Rank2Cert890.rows.all certR2 = true := rfl
theorem congruent899 : ∀ x, x ∈ CongruentPoints899.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints899.pts cert899
theorem congruent_rank2zzzzzzzzzf : ∀ x, x ∈ Rank2Cert890.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert890.rows cert_r2zzzzzzzzzf

theorem cert900 : CongruentPoints900.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzg : Rank2Cert891.rows.all certR2 = true := rfl
theorem congruent900 : ∀ x, x ∈ CongruentPoints900.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints900.pts cert900
theorem congruent_rank2zzzzzzzzzg : ∀ x, x ∈ Rank2Cert891.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert891.rows cert_r2zzzzzzzzzg

theorem cert901 : CongruentPoints901.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzh : Rank2Cert892.rows.all certR2 = true := rfl
theorem congruent901 : ∀ x, x ∈ CongruentPoints901.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints901.pts cert901
theorem congruent_rank2zzzzzzzzzh : ∀ x, x ∈ Rank2Cert892.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert892.rows cert_r2zzzzzzzzzh

theorem cert902 : CongruentPoints902.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzi : Rank2Cert893.rows.all certR2 = true := rfl
theorem congruent902 : ∀ x, x ∈ CongruentPoints902.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints902.pts cert902
theorem congruent_rank2zzzzzzzzzi : ∀ x, x ∈ Rank2Cert893.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert893.rows cert_r2zzzzzzzzzi

theorem cert903 : CongruentPoints903.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzj : Rank2Cert894.rows.all certR2 = true := rfl
theorem congruent903 : ∀ x, x ∈ CongruentPoints903.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints903.pts cert903
theorem congruent_rank2zzzzzzzzzj : ∀ x, x ∈ Rank2Cert894.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert894.rows cert_r2zzzzzzzzzj

theorem cert904 : CongruentPoints904.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzk : Rank2Cert895.rows.all certR2 = true := rfl
theorem congruent904 : ∀ x, x ∈ CongruentPoints904.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints904.pts cert904
theorem congruent_rank2zzzzzzzzzk : ∀ x, x ∈ Rank2Cert895.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert895.rows cert_r2zzzzzzzzzk

theorem cert905 : CongruentPoints905.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzl : Rank2Cert896.rows.all certR2 = true := rfl
theorem congruent905 : ∀ x, x ∈ CongruentPoints905.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints905.pts cert905
theorem congruent_rank2zzzzzzzzzl : ∀ x, x ∈ Rank2Cert896.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert896.rows cert_r2zzzzzzzzzl

theorem cert906 : CongruentPoints906.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzm : Rank2Cert897.rows.all certR2 = true := rfl
theorem congruent906 : ∀ x, x ∈ CongruentPoints906.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints906.pts cert906
theorem congruent_rank2zzzzzzzzzm : ∀ x, x ∈ Rank2Cert897.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert897.rows cert_r2zzzzzzzzzm

theorem cert907 : CongruentPoints907.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzn : Rank2Cert898.rows.all certR2 = true := rfl
theorem congruent907 : ∀ x, x ∈ CongruentPoints907.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints907.pts cert907
theorem congruent_rank2zzzzzzzzzn : ∀ x, x ∈ Rank2Cert898.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert898.rows cert_r2zzzzzzzzzn

theorem cert908 : CongruentPoints908.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzo : Rank2Cert899.rows.all certR2 = true := rfl
theorem congruent908 : ∀ x, x ∈ CongruentPoints908.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints908.pts cert908
theorem congruent_rank2zzzzzzzzzo : ∀ x, x ∈ Rank2Cert899.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert899.rows cert_r2zzzzzzzzzo

theorem cert909 : CongruentPoints909.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzp : Rank2Cert900.rows.all certR2 = true := rfl
theorem congruent909 : ∀ x, x ∈ CongruentPoints909.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints909.pts cert909
theorem congruent_rank2zzzzzzzzzp : ∀ x, x ∈ Rank2Cert900.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert900.rows cert_r2zzzzzzzzzp

theorem cert910 : CongruentPoints910.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzq : Rank2Cert901.rows.all certR2 = true := rfl
theorem congruent910 : ∀ x, x ∈ CongruentPoints910.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints910.pts cert910
theorem congruent_rank2zzzzzzzzzq : ∀ x, x ∈ Rank2Cert901.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert901.rows cert_r2zzzzzzzzzq

theorem cert911 : CongruentPoints911.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzr : Rank2Cert902.rows.all certR2 = true := rfl
theorem congruent911 : ∀ x, x ∈ CongruentPoints911.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints911.pts cert911
theorem congruent_rank2zzzzzzzzzr : ∀ x, x ∈ Rank2Cert902.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert902.rows cert_r2zzzzzzzzzr

theorem cert912 : CongruentPoints912.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzs : Rank2Cert903.rows.all certR2 = true := rfl
theorem congruent912 : ∀ x, x ∈ CongruentPoints912.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints912.pts cert912
theorem congruent_rank2zzzzzzzzzs : ∀ x, x ∈ Rank2Cert903.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert903.rows cert_r2zzzzzzzzzs

theorem cert913 : CongruentPoints913.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzt : Rank2Cert904.rows.all certR2 = true := rfl
theorem congruent913 : ∀ x, x ∈ CongruentPoints913.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints913.pts cert913
theorem congruent_rank2zzzzzzzzzt : ∀ x, x ∈ Rank2Cert904.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert904.rows cert_r2zzzzzzzzzt

theorem cert914 : CongruentPoints914.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzu : Rank2Cert905.rows.all certR2 = true := rfl
theorem congruent914 : ∀ x, x ∈ CongruentPoints914.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints914.pts cert914
theorem congruent_rank2zzzzzzzzzu : ∀ x, x ∈ Rank2Cert905.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert905.rows cert_r2zzzzzzzzzu

theorem cert915 : CongruentPoints915.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzv : Rank2Cert906.rows.all certR2 = true := rfl
theorem congruent915 : ∀ x, x ∈ CongruentPoints915.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints915.pts cert915
theorem congruent_rank2zzzzzzzzzv : ∀ x, x ∈ Rank2Cert906.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert906.rows cert_r2zzzzzzzzzv

theorem cert916 : CongruentPoints916.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzw : Rank2Cert907.rows.all certR2 = true := rfl
theorem congruent916 : ∀ x, x ∈ CongruentPoints916.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints916.pts cert916
theorem congruent_rank2zzzzzzzzzw : ∀ x, x ∈ Rank2Cert907.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert907.rows cert_r2zzzzzzzzzw

theorem cert917 : CongruentPoints917.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzx : Rank2Cert908.rows.all certR2 = true := rfl
theorem congruent917 : ∀ x, x ∈ CongruentPoints917.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints917.pts cert917
theorem congruent_rank2zzzzzzzzzx : ∀ x, x ∈ Rank2Cert908.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert908.rows cert_r2zzzzzzzzzx

theorem cert918 : CongruentPoints918.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzy : Rank2Cert909.rows.all certR2 = true := rfl
theorem congruent918 : ∀ x, x ∈ CongruentPoints918.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints918.pts cert918
theorem congruent_rank2zzzzzzzzzy : ∀ x, x ∈ Rank2Cert909.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert909.rows cert_r2zzzzzzzzzy

theorem cert919 : CongruentPoints919.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzz : Rank2Cert910.rows.all certR2 = true := rfl
theorem congruent919 : ∀ x, x ∈ CongruentPoints919.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints919.pts cert919
theorem congruent_rank2zzzzzzzzzz : ∀ x, x ∈ Rank2Cert910.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert910.rows cert_r2zzzzzzzzzz

theorem cert920 : CongruentPoints920.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzza : Rank2Cert911.rows.all certR2 = true := rfl
theorem congruent920 : ∀ x, x ∈ CongruentPoints920.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints920.pts cert920
theorem congruent_rank2zzzzzzzzzza : ∀ x, x ∈ Rank2Cert911.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert911.rows cert_r2zzzzzzzzzza

theorem cert921 : CongruentPoints921.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzb : Rank2Cert912.rows.all certR2 = true := rfl
theorem congruent921 : ∀ x, x ∈ CongruentPoints921.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints921.pts cert921
theorem congruent_rank2zzzzzzzzzzb : ∀ x, x ∈ Rank2Cert912.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert912.rows cert_r2zzzzzzzzzzb

theorem cert922 : CongruentPoints922.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzc : Rank2Cert913.rows.all certR2 = true := rfl
theorem congruent922 : ∀ x, x ∈ CongruentPoints922.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints922.pts cert922
theorem congruent_rank2zzzzzzzzzzc : ∀ x, x ∈ Rank2Cert913.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert913.rows cert_r2zzzzzzzzzzc

theorem cert923 : CongruentPoints923.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzd : Rank2Cert914.rows.all certR2 = true := rfl
theorem congruent923 : ∀ x, x ∈ CongruentPoints923.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints923.pts cert923
theorem congruent_rank2zzzzzzzzzzd : ∀ x, x ∈ Rank2Cert914.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert914.rows cert_r2zzzzzzzzzzd

theorem cert924 : CongruentPoints924.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzze : Rank2Cert915.rows.all certR2 = true := rfl
theorem congruent924 : ∀ x, x ∈ CongruentPoints924.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints924.pts cert924
theorem congruent_rank2zzzzzzzzzze : ∀ x, x ∈ Rank2Cert915.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert915.rows cert_r2zzzzzzzzzze

theorem cert925 : CongruentPoints925.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzf : Rank2Cert916.rows.all certR2 = true := rfl
theorem congruent925 : ∀ x, x ∈ CongruentPoints925.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints925.pts cert925
theorem congruent_rank2zzzzzzzzzzf : ∀ x, x ∈ Rank2Cert916.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert916.rows cert_r2zzzzzzzzzzf

theorem cert926 : CongruentPoints926.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzg : Rank2Cert917.rows.all certR2 = true := rfl
theorem congruent926 : ∀ x, x ∈ CongruentPoints926.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints926.pts cert926
theorem congruent_rank2zzzzzzzzzzg : ∀ x, x ∈ Rank2Cert917.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert917.rows cert_r2zzzzzzzzzzg

theorem cert927 : CongruentPoints927.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzh : Rank2Cert918.rows.all certR2 = true := rfl
theorem congruent927 : ∀ x, x ∈ CongruentPoints927.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints927.pts cert927
theorem congruent_rank2zzzzzzzzzzh : ∀ x, x ∈ Rank2Cert918.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert918.rows cert_r2zzzzzzzzzzh

theorem cert928 : CongruentPoints928.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzi : Rank2Cert919.rows.all certR2 = true := rfl
theorem congruent928 : ∀ x, x ∈ CongruentPoints928.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints928.pts cert928
theorem congruent_rank2zzzzzzzzzzi : ∀ x, x ∈ Rank2Cert919.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert919.rows cert_r2zzzzzzzzzzi

theorem cert929 : CongruentPoints929.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzj : Rank2Cert920.rows.all certR2 = true := rfl
theorem congruent929 : ∀ x, x ∈ CongruentPoints929.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints929.pts cert929
theorem congruent_rank2zzzzzzzzzzj : ∀ x, x ∈ Rank2Cert920.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert920.rows cert_r2zzzzzzzzzzj

theorem cert930 : CongruentPoints930.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzk : Rank2Cert921.rows.all certR2 = true := rfl
theorem congruent930 : ∀ x, x ∈ CongruentPoints930.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints930.pts cert930
theorem congruent_rank2zzzzzzzzzzk : ∀ x, x ∈ Rank2Cert921.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert921.rows cert_r2zzzzzzzzzzk

theorem cert931 : CongruentPoints931.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzl : Rank2Cert922.rows.all certR2 = true := rfl
theorem congruent931 : ∀ x, x ∈ CongruentPoints931.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints931.pts cert931
theorem congruent_rank2zzzzzzzzzzl : ∀ x, x ∈ Rank2Cert922.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert922.rows cert_r2zzzzzzzzzzl

theorem cert932 : CongruentPoints932.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzm : Rank2Cert923.rows.all certR2 = true := rfl
theorem congruent932 : ∀ x, x ∈ CongruentPoints932.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints932.pts cert932
theorem congruent_rank2zzzzzzzzzzm : ∀ x, x ∈ Rank2Cert923.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert923.rows cert_r2zzzzzzzzzzm

theorem cert933 : CongruentPoints933.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzn : Rank2Cert924.rows.all certR2 = true := rfl
theorem congruent933 : ∀ x, x ∈ CongruentPoints933.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints933.pts cert933
theorem congruent_rank2zzzzzzzzzzn : ∀ x, x ∈ Rank2Cert924.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert924.rows cert_r2zzzzzzzzzzn

theorem cert934 : CongruentPoints934.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzo : Rank2Cert925.rows.all certR2 = true := rfl
theorem congruent934 : ∀ x, x ∈ CongruentPoints934.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints934.pts cert934
theorem congruent_rank2zzzzzzzzzzo : ∀ x, x ∈ Rank2Cert925.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert925.rows cert_r2zzzzzzzzzzo

theorem cert935 : CongruentPoints935.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzp : Rank2Cert926.rows.all certR2 = true := rfl
theorem congruent935 : ∀ x, x ∈ CongruentPoints935.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints935.pts cert935
theorem congruent_rank2zzzzzzzzzzp : ∀ x, x ∈ Rank2Cert926.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert926.rows cert_r2zzzzzzzzzzp

theorem cert936 : CongruentPoints936.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzq : Rank2Cert927.rows.all certR2 = true := rfl
theorem congruent936 : ∀ x, x ∈ CongruentPoints936.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints936.pts cert936
theorem congruent_rank2zzzzzzzzzzq : ∀ x, x ∈ Rank2Cert927.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert927.rows cert_r2zzzzzzzzzzq

theorem cert937 : CongruentPoints937.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzr : Rank2Cert928.rows.all certR2 = true := rfl
theorem congruent937 : ∀ x, x ∈ CongruentPoints937.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints937.pts cert937
theorem congruent_rank2zzzzzzzzzzr : ∀ x, x ∈ Rank2Cert928.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert928.rows cert_r2zzzzzzzzzzr

theorem cert938 : CongruentPoints938.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzs : Rank2Cert929.rows.all certR2 = true := rfl
theorem congruent938 : ∀ x, x ∈ CongruentPoints938.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints938.pts cert938
theorem congruent_rank2zzzzzzzzzzs : ∀ x, x ∈ Rank2Cert929.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert929.rows cert_r2zzzzzzzzzzs

theorem cert939 : CongruentPoints939.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzt : Rank2Cert930.rows.all certR2 = true := rfl
theorem congruent939 : ∀ x, x ∈ CongruentPoints939.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints939.pts cert939
theorem congruent_rank2zzzzzzzzzzt : ∀ x, x ∈ Rank2Cert930.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert930.rows cert_r2zzzzzzzzzzt

theorem cert940 : CongruentPoints940.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzu : Rank2Cert931.rows.all certR2 = true := rfl
theorem congruent940 : ∀ x, x ∈ CongruentPoints940.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints940.pts cert940
theorem congruent_rank2zzzzzzzzzzu : ∀ x, x ∈ Rank2Cert931.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert931.rows cert_r2zzzzzzzzzzu

theorem cert941 : CongruentPoints941.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzv : Rank2Cert932.rows.all certR2 = true := rfl
theorem congruent941 : ∀ x, x ∈ CongruentPoints941.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints941.pts cert941
theorem congruent_rank2zzzzzzzzzzv : ∀ x, x ∈ Rank2Cert932.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert932.rows cert_r2zzzzzzzzzzv

theorem cert942 : CongruentPoints942.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzw : Rank2Cert933.rows.all certR2 = true := rfl
theorem congruent942 : ∀ x, x ∈ CongruentPoints942.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints942.pts cert942
theorem congruent_rank2zzzzzzzzzzw : ∀ x, x ∈ Rank2Cert933.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert933.rows cert_r2zzzzzzzzzzw

theorem cert943 : CongruentPoints943.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzx : Rank2Cert934.rows.all certR2 = true := rfl
theorem congruent943 : ∀ x, x ∈ CongruentPoints943.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints943.pts cert943
theorem congruent_rank2zzzzzzzzzzx : ∀ x, x ∈ Rank2Cert934.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert934.rows cert_r2zzzzzzzzzzx

theorem cert944 : CongruentPoints944.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzy : Rank2Cert935.rows.all certR2 = true := rfl
theorem congruent944 : ∀ x, x ∈ CongruentPoints944.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints944.pts cert944
theorem congruent_rank2zzzzzzzzzzy : ∀ x, x ∈ Rank2Cert935.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert935.rows cert_r2zzzzzzzzzzy

theorem cert945 : CongruentPoints945.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzz : Rank2Cert936.rows.all certR2 = true := rfl
theorem congruent945 : ∀ x, x ∈ CongruentPoints945.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints945.pts cert945
theorem congruent_rank2zzzzzzzzzzz : ∀ x, x ∈ Rank2Cert936.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert936.rows cert_r2zzzzzzzzzzz

theorem cert946 : CongruentPoints946.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzza : Rank2Cert937.rows.all certR2 = true := rfl
theorem congruent946 : ∀ x, x ∈ CongruentPoints946.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints946.pts cert946
theorem congruent_rank2zzzzzzzzzzza : ∀ x, x ∈ Rank2Cert937.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert937.rows cert_r2zzzzzzzzzzza

theorem cert947 : CongruentPoints947.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzb : Rank2Cert938.rows.all certR2 = true := rfl
theorem congruent947 : ∀ x, x ∈ CongruentPoints947.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints947.pts cert947
theorem congruent_rank2zzzzzzzzzzzb : ∀ x, x ∈ Rank2Cert938.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert938.rows cert_r2zzzzzzzzzzzb

theorem cert948 : CongruentPoints948.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzc : Rank2Cert939.rows.all certR2 = true := rfl
theorem congruent948 : ∀ x, x ∈ CongruentPoints948.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints948.pts cert948
theorem congruent_rank2zzzzzzzzzzzc : ∀ x, x ∈ Rank2Cert939.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert939.rows cert_r2zzzzzzzzzzzc

theorem cert949 : CongruentPoints949.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzd : Rank2Cert940.rows.all certR2 = true := rfl
theorem congruent949 : ∀ x, x ∈ CongruentPoints949.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints949.pts cert949
theorem congruent_rank2zzzzzzzzzzzd : ∀ x, x ∈ Rank2Cert940.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert940.rows cert_r2zzzzzzzzzzzd

theorem cert950 : CongruentPoints950.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzze : Rank2Cert941.rows.all certR2 = true := rfl
theorem congruent950 : ∀ x, x ∈ CongruentPoints950.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints950.pts cert950
theorem congruent_rank2zzzzzzzzzzze : ∀ x, x ∈ Rank2Cert941.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert941.rows cert_r2zzzzzzzzzzze

theorem cert951 : CongruentPoints951.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzf : Rank2Cert942.rows.all certR2 = true := rfl
theorem congruent951 : ∀ x, x ∈ CongruentPoints951.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints951.pts cert951
theorem congruent_rank2zzzzzzzzzzzf : ∀ x, x ∈ Rank2Cert942.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert942.rows cert_r2zzzzzzzzzzzf

theorem cert952 : CongruentPoints952.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzg : Rank2Cert943.rows.all certR2 = true := rfl
theorem congruent952 : ∀ x, x ∈ CongruentPoints952.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints952.pts cert952
theorem congruent_rank2zzzzzzzzzzzg : ∀ x, x ∈ Rank2Cert943.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert943.rows cert_r2zzzzzzzzzzzg

theorem cert953 : CongruentPoints953.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzh : Rank2Cert944.rows.all certR2 = true := rfl
theorem congruent953 : ∀ x, x ∈ CongruentPoints953.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints953.pts cert953
theorem congruent_rank2zzzzzzzzzzzh : ∀ x, x ∈ Rank2Cert944.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert944.rows cert_r2zzzzzzzzzzzh

theorem cert954 : CongruentPoints954.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzi : Rank2Cert945.rows.all certR2 = true := rfl
theorem congruent954 : ∀ x, x ∈ CongruentPoints954.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints954.pts cert954
theorem congruent_rank2zzzzzzzzzzzi : ∀ x, x ∈ Rank2Cert945.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert945.rows cert_r2zzzzzzzzzzzi

theorem cert955 : CongruentPoints955.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzj : Rank2Cert946.rows.all certR2 = true := rfl
theorem congruent955 : ∀ x, x ∈ CongruentPoints955.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints955.pts cert955
theorem congruent_rank2zzzzzzzzzzzj : ∀ x, x ∈ Rank2Cert946.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert946.rows cert_r2zzzzzzzzzzzj

theorem cert956 : CongruentPoints956.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzk : Rank2Cert947.rows.all certR2 = true := rfl
theorem congruent956 : ∀ x, x ∈ CongruentPoints956.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints956.pts cert956
theorem congruent_rank2zzzzzzzzzzzk : ∀ x, x ∈ Rank2Cert947.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert947.rows cert_r2zzzzzzzzzzzk

theorem cert957 : CongruentPoints957.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzl : Rank2Cert948.rows.all certR2 = true := rfl
theorem congruent957 : ∀ x, x ∈ CongruentPoints957.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints957.pts cert957
theorem congruent_rank2zzzzzzzzzzzl : ∀ x, x ∈ Rank2Cert948.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert948.rows cert_r2zzzzzzzzzzzl

theorem cert958 : CongruentPoints958.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzm : Rank2Cert949.rows.all certR2 = true := rfl
theorem congruent958 : ∀ x, x ∈ CongruentPoints958.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints958.pts cert958
theorem congruent_rank2zzzzzzzzzzzm : ∀ x, x ∈ Rank2Cert949.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert949.rows cert_r2zzzzzzzzzzzm

theorem cert959 : CongruentPoints959.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzn : Rank2Cert950.rows.all certR2 = true := rfl
theorem congruent959 : ∀ x, x ∈ CongruentPoints959.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints959.pts cert959
theorem congruent_rank2zzzzzzzzzzzn : ∀ x, x ∈ Rank2Cert950.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert950.rows cert_r2zzzzzzzzzzzn

theorem cert960 : CongruentPoints960.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzo : Rank2Cert951.rows.all certR2 = true := rfl
theorem congruent960 : ∀ x, x ∈ CongruentPoints960.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints960.pts cert960
theorem congruent_rank2zzzzzzzzzzzo : ∀ x, x ∈ Rank2Cert951.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert951.rows cert_r2zzzzzzzzzzzo

theorem cert961 : CongruentPoints961.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzp : Rank2Cert952.rows.all certR2 = true := rfl
theorem congruent961 : ∀ x, x ∈ CongruentPoints961.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints961.pts cert961
theorem congruent_rank2zzzzzzzzzzzp : ∀ x, x ∈ Rank2Cert952.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert952.rows cert_r2zzzzzzzzzzzp

theorem cert962 : CongruentPoints962.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzq : Rank2Cert953.rows.all certR2 = true := rfl
theorem congruent962 : ∀ x, x ∈ CongruentPoints962.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints962.pts cert962
theorem congruent_rank2zzzzzzzzzzzq : ∀ x, x ∈ Rank2Cert953.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert953.rows cert_r2zzzzzzzzzzzq

theorem cert963 : CongruentPoints963.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzr : Rank2Cert954.rows.all certR2 = true := rfl
theorem congruent963 : ∀ x, x ∈ CongruentPoints963.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints963.pts cert963
theorem congruent_rank2zzzzzzzzzzzr : ∀ x, x ∈ Rank2Cert954.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert954.rows cert_r2zzzzzzzzzzzr

theorem cert964 : CongruentPoints964.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzs : Rank2Cert955.rows.all certR2 = true := rfl
theorem congruent964 : ∀ x, x ∈ CongruentPoints964.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints964.pts cert964
theorem congruent_rank2zzzzzzzzzzzs : ∀ x, x ∈ Rank2Cert955.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert955.rows cert_r2zzzzzzzzzzzs

theorem cert965 : CongruentPoints965.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzt : Rank2Cert956.rows.all certR2 = true := rfl
theorem congruent965 : ∀ x, x ∈ CongruentPoints965.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints965.pts cert965
theorem congruent_rank2zzzzzzzzzzzt : ∀ x, x ∈ Rank2Cert956.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert956.rows cert_r2zzzzzzzzzzzt

theorem cert966 : CongruentPoints966.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzu : Rank2Cert957.rows.all certR2 = true := rfl
theorem congruent966 : ∀ x, x ∈ CongruentPoints966.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints966.pts cert966
theorem congruent_rank2zzzzzzzzzzzu : ∀ x, x ∈ Rank2Cert957.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert957.rows cert_r2zzzzzzzzzzzu

theorem cert967 : CongruentPoints967.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzv : Rank2Cert958.rows.all certR2 = true := rfl
theorem congruent967 : ∀ x, x ∈ CongruentPoints967.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints967.pts cert967
theorem congruent_rank2zzzzzzzzzzzv : ∀ x, x ∈ Rank2Cert958.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert958.rows cert_r2zzzzzzzzzzzv

theorem cert968 : CongruentPoints968.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzw : Rank2Cert959.rows.all certR2 = true := rfl
theorem congruent968 : ∀ x, x ∈ CongruentPoints968.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints968.pts cert968
theorem congruent_rank2zzzzzzzzzzzw : ∀ x, x ∈ Rank2Cert959.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert959.rows cert_r2zzzzzzzzzzzw

theorem cert969 : CongruentPoints969.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzx : Rank2Cert960.rows.all certR2 = true := rfl
theorem congruent969 : ∀ x, x ∈ CongruentPoints969.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints969.pts cert969
theorem congruent_rank2zzzzzzzzzzzx : ∀ x, x ∈ Rank2Cert960.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert960.rows cert_r2zzzzzzzzzzzx

theorem cert970 : CongruentPoints970.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzy : Rank2Cert961.rows.all certR2 = true := rfl
theorem congruent970 : ∀ x, x ∈ CongruentPoints970.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints970.pts cert970
theorem congruent_rank2zzzzzzzzzzzy : ∀ x, x ∈ Rank2Cert961.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert961.rows cert_r2zzzzzzzzzzzy

theorem cert971 : CongruentPoints971.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzz : Rank2Cert962.rows.all certR2 = true := rfl
theorem congruent971 : ∀ x, x ∈ CongruentPoints971.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints971.pts cert971
theorem congruent_rank2zzzzzzzzzzzz : ∀ x, x ∈ Rank2Cert962.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert962.rows cert_r2zzzzzzzzzzzz

theorem cert972 : CongruentPoints972.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzza : Rank2Cert963.rows.all certR2 = true := rfl
theorem congruent972 : ∀ x, x ∈ CongruentPoints972.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints972.pts cert972
theorem congruent_rank2zzzzzzzzzzzza : ∀ x, x ∈ Rank2Cert963.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert963.rows cert_r2zzzzzzzzzzzza

theorem cert973 : CongruentPoints973.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzb : Rank2Cert964.rows.all certR2 = true := rfl
theorem congruent973 : ∀ x, x ∈ CongruentPoints973.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints973.pts cert973
theorem congruent_rank2zzzzzzzzzzzzb : ∀ x, x ∈ Rank2Cert964.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert964.rows cert_r2zzzzzzzzzzzzb

theorem cert974 : CongruentPoints974.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzc : Rank2Cert965.rows.all certR2 = true := rfl
theorem congruent974 : ∀ x, x ∈ CongruentPoints974.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints974.pts cert974
theorem congruent_rank2zzzzzzzzzzzzc : ∀ x, x ∈ Rank2Cert965.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert965.rows cert_r2zzzzzzzzzzzzc

theorem cert975 : CongruentPoints975.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzd : Rank2Cert966.rows.all certR2 = true := rfl
theorem congruent975 : ∀ x, x ∈ CongruentPoints975.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints975.pts cert975
theorem congruent_rank2zzzzzzzzzzzzd : ∀ x, x ∈ Rank2Cert966.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert966.rows cert_r2zzzzzzzzzzzzd

theorem cert976 : CongruentPoints976.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzze : Rank2Cert967.rows.all certR2 = true := rfl
theorem congruent976 : ∀ x, x ∈ CongruentPoints976.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints976.pts cert976
theorem congruent_rank2zzzzzzzzzzzze : ∀ x, x ∈ Rank2Cert967.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert967.rows cert_r2zzzzzzzzzzzze

theorem cert977 : CongruentPoints977.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzf : Rank2Cert968.rows.all certR2 = true := rfl
theorem congruent977 : ∀ x, x ∈ CongruentPoints977.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints977.pts cert977
theorem congruent_rank2zzzzzzzzzzzzf : ∀ x, x ∈ Rank2Cert968.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert968.rows cert_r2zzzzzzzzzzzzf

theorem cert978 : CongruentPoints978.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzg : Rank2Cert969.rows.all certR2 = true := rfl
theorem congruent978 : ∀ x, x ∈ CongruentPoints978.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints978.pts cert978
theorem congruent_rank2zzzzzzzzzzzzg : ∀ x, x ∈ Rank2Cert969.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert969.rows cert_r2zzzzzzzzzzzzg

theorem cert979 : CongruentPoints979.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzh : Rank2Cert970.rows.all certR2 = true := rfl
theorem congruent979 : ∀ x, x ∈ CongruentPoints979.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints979.pts cert979
theorem congruent_rank2zzzzzzzzzzzzh : ∀ x, x ∈ Rank2Cert970.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert970.rows cert_r2zzzzzzzzzzzzh

theorem cert980 : CongruentPoints980.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzi : Rank2Cert971.rows.all certR2 = true := rfl
theorem congruent980 : ∀ x, x ∈ CongruentPoints980.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints980.pts cert980
theorem congruent_rank2zzzzzzzzzzzzi : ∀ x, x ∈ Rank2Cert971.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert971.rows cert_r2zzzzzzzzzzzzi

theorem cert981 : CongruentPoints981.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzj : Rank2Cert972.rows.all certR2 = true := rfl
theorem congruent981 : ∀ x, x ∈ CongruentPoints981.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints981.pts cert981
theorem congruent_rank2zzzzzzzzzzzzj : ∀ x, x ∈ Rank2Cert972.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert972.rows cert_r2zzzzzzzzzzzzj

theorem cert982 : CongruentPoints982.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzk : Rank2Cert973.rows.all certR2 = true := rfl
theorem congruent982 : ∀ x, x ∈ CongruentPoints982.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints982.pts cert982
theorem congruent_rank2zzzzzzzzzzzzk : ∀ x, x ∈ Rank2Cert973.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert973.rows cert_r2zzzzzzzzzzzzk

theorem cert983 : CongruentPoints983.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzl : Rank2Cert974.rows.all certR2 = true := rfl
theorem congruent983 : ∀ x, x ∈ CongruentPoints983.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints983.pts cert983
theorem congruent_rank2zzzzzzzzzzzzl : ∀ x, x ∈ Rank2Cert974.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert974.rows cert_r2zzzzzzzzzzzzl

theorem cert984 : CongruentPoints984.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzm : Rank2Cert975.rows.all certR2 = true := rfl
theorem congruent984 : ∀ x, x ∈ CongruentPoints984.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints984.pts cert984
theorem congruent_rank2zzzzzzzzzzzzm : ∀ x, x ∈ Rank2Cert975.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert975.rows cert_r2zzzzzzzzzzzzm

theorem cert985 : CongruentPoints985.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzn : Rank2Cert976.rows.all certR2 = true := rfl
theorem congruent985 : ∀ x, x ∈ CongruentPoints985.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints985.pts cert985
theorem congruent_rank2zzzzzzzzzzzzn : ∀ x, x ∈ Rank2Cert976.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert976.rows cert_r2zzzzzzzzzzzzn

theorem cert986 : CongruentPoints986.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzo : Rank2Cert977.rows.all certR2 = true := rfl
theorem congruent986 : ∀ x, x ∈ CongruentPoints986.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints986.pts cert986
theorem congruent_rank2zzzzzzzzzzzzo : ∀ x, x ∈ Rank2Cert977.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert977.rows cert_r2zzzzzzzzzzzzo

theorem cert987 : CongruentPoints987.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzp : Rank2Cert978.rows.all certR2 = true := rfl
theorem congruent987 : ∀ x, x ∈ CongruentPoints987.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints987.pts cert987
theorem congruent_rank2zzzzzzzzzzzzp : ∀ x, x ∈ Rank2Cert978.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert978.rows cert_r2zzzzzzzzzzzzp

theorem cert988 : CongruentPoints988.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzq : Rank2Cert979.rows.all certR2 = true := rfl
theorem congruent988 : ∀ x, x ∈ CongruentPoints988.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints988.pts cert988
theorem congruent_rank2zzzzzzzzzzzzq : ∀ x, x ∈ Rank2Cert979.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert979.rows cert_r2zzzzzzzzzzzzq

theorem cert989 : CongruentPoints989.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzr : Rank2Cert980.rows.all certR2 = true := rfl
theorem congruent989 : ∀ x, x ∈ CongruentPoints989.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints989.pts cert989
theorem congruent_rank2zzzzzzzzzzzzr : ∀ x, x ∈ Rank2Cert980.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert980.rows cert_r2zzzzzzzzzzzzr

theorem cert990 : CongruentPoints990.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzs : Rank2Cert981.rows.all certR2 = true := rfl
theorem congruent990 : ∀ x, x ∈ CongruentPoints990.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints990.pts cert990
theorem congruent_rank2zzzzzzzzzzzzs : ∀ x, x ∈ Rank2Cert981.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert981.rows cert_r2zzzzzzzzzzzzs

theorem cert991 : CongruentPoints991.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzt : Rank2Cert982.rows.all certR2 = true := rfl
theorem congruent991 : ∀ x, x ∈ CongruentPoints991.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints991.pts cert991
theorem congruent_rank2zzzzzzzzzzzzt : ∀ x, x ∈ Rank2Cert982.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert982.rows cert_r2zzzzzzzzzzzzt

theorem cert992 : CongruentPoints992.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzu : Rank2Cert983.rows.all certR2 = true := rfl
theorem congruent992 : ∀ x, x ∈ CongruentPoints992.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints992.pts cert992
theorem congruent_rank2zzzzzzzzzzzzu : ∀ x, x ∈ Rank2Cert983.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert983.rows cert_r2zzzzzzzzzzzzu

theorem cert993 : CongruentPoints993.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzv : Rank2Cert984.rows.all certR2 = true := rfl
theorem congruent993 : ∀ x, x ∈ CongruentPoints993.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints993.pts cert993
theorem congruent_rank2zzzzzzzzzzzzv : ∀ x, x ∈ Rank2Cert984.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert984.rows cert_r2zzzzzzzzzzzzv

theorem cert994 : CongruentPoints994.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzw : Rank2Cert985.rows.all certR2 = true := rfl
theorem congruent994 : ∀ x, x ∈ CongruentPoints994.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints994.pts cert994
theorem congruent_rank2zzzzzzzzzzzzw : ∀ x, x ∈ Rank2Cert985.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert985.rows cert_r2zzzzzzzzzzzzw

theorem cert995 : CongruentPoints995.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzx : Rank2Cert986.rows.all certR2 = true := rfl
theorem congruent995 : ∀ x, x ∈ CongruentPoints995.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints995.pts cert995
theorem congruent_rank2zzzzzzzzzzzzx : ∀ x, x ∈ Rank2Cert986.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert986.rows cert_r2zzzzzzzzzzzzx

theorem cert996 : CongruentPoints996.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzy : Rank2Cert987.rows.all certR2 = true := rfl
theorem congruent996 : ∀ x, x ∈ CongruentPoints996.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints996.pts cert996
theorem congruent_rank2zzzzzzzzzzzzy : ∀ x, x ∈ Rank2Cert987.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert987.rows cert_r2zzzzzzzzzzzzy

theorem cert997 : CongruentPoints997.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzz : Rank2Cert988.rows.all certR2 = true := rfl
theorem congruent997 : ∀ x, x ∈ CongruentPoints997.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints997.pts cert997
theorem congruent_rank2zzzzzzzzzzzzz : ∀ x, x ∈ Rank2Cert988.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert988.rows cert_r2zzzzzzzzzzzzz

theorem cert998 : CongruentPoints998.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzza : Rank2Cert989.rows.all certR2 = true := rfl
theorem congruent998 : ∀ x, x ∈ CongruentPoints998.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints998.pts cert998
theorem congruent_rank2zzzzzzzzzzzzza : ∀ x, x ∈ Rank2Cert989.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert989.rows cert_r2zzzzzzzzzzzzza

theorem cert999 : CongruentPoints999.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzb : Rank2Cert990.rows.all certR2 = true := rfl
theorem congruent999 : ∀ x, x ∈ CongruentPoints999.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints999.pts cert999
theorem congruent_rank2zzzzzzzzzzzzzb : ∀ x, x ∈ Rank2Cert990.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert990.rows cert_r2zzzzzzzzzzzzzb

theorem cert1000 : CongruentPoints1000.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzc : Rank2Cert991.rows.all certR2 = true := rfl
theorem congruent1000 : ∀ x, x ∈ CongruentPoints1000.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1000.pts cert1000
theorem congruent_rank2zzzzzzzzzzzzzc : ∀ x, x ∈ Rank2Cert991.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert991.rows cert_r2zzzzzzzzzzzzzc

theorem cert1001 : CongruentPoints1001.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzd : Rank2Cert992.rows.all certR2 = true := rfl
theorem congruent1001 : ∀ x, x ∈ CongruentPoints1001.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1001.pts cert1001
theorem congruent_rank2zzzzzzzzzzzzzd : ∀ x, x ∈ Rank2Cert992.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert992.rows cert_r2zzzzzzzzzzzzzd

theorem cert1002 : CongruentPoints1002.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzze : Rank2Cert993.rows.all certR2 = true := rfl
theorem congruent1002 : ∀ x, x ∈ CongruentPoints1002.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1002.pts cert1002
theorem congruent_rank2zzzzzzzzzzzzze : ∀ x, x ∈ Rank2Cert993.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert993.rows cert_r2zzzzzzzzzzzzze

theorem cert1003 : CongruentPoints1003.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzf : Rank2Cert994.rows.all certR2 = true := rfl
theorem congruent1003 : ∀ x, x ∈ CongruentPoints1003.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1003.pts cert1003
theorem congruent_rank2zzzzzzzzzzzzzf : ∀ x, x ∈ Rank2Cert994.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert994.rows cert_r2zzzzzzzzzzzzzf

theorem cert1004 : CongruentPoints1004.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzg : Rank2Cert995.rows.all certR2 = true := rfl
theorem congruent1004 : ∀ x, x ∈ CongruentPoints1004.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1004.pts cert1004
theorem congruent_rank2zzzzzzzzzzzzzg : ∀ x, x ∈ Rank2Cert995.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert995.rows cert_r2zzzzzzzzzzzzzg

theorem cert1005 : CongruentPoints1005.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzh : Rank2Cert996.rows.all certR2 = true := rfl
theorem congruent1005 : ∀ x, x ∈ CongruentPoints1005.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1005.pts cert1005
theorem congruent_rank2zzzzzzzzzzzzzh : ∀ x, x ∈ Rank2Cert996.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert996.rows cert_r2zzzzzzzzzzzzzh

theorem cert1006 : CongruentPoints1006.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzi : Rank2Cert997.rows.all certR2 = true := rfl
theorem congruent1006 : ∀ x, x ∈ CongruentPoints1006.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1006.pts cert1006
theorem congruent_rank2zzzzzzzzzzzzzi : ∀ x, x ∈ Rank2Cert997.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert997.rows cert_r2zzzzzzzzzzzzzi

theorem cert1007 : CongruentPoints1007.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzj : Rank2Cert998.rows.all certR2 = true := rfl
theorem congruent1007 : ∀ x, x ∈ CongruentPoints1007.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1007.pts cert1007
theorem congruent_rank2zzzzzzzzzzzzzj : ∀ x, x ∈ Rank2Cert998.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert998.rows cert_r2zzzzzzzzzzzzzj

theorem cert1008 : CongruentPoints1008.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzk : Rank2Cert999.rows.all certR2 = true := rfl
theorem congruent1008 : ∀ x, x ∈ CongruentPoints1008.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1008.pts cert1008
theorem congruent_rank2zzzzzzzzzzzzzk : ∀ x, x ∈ Rank2Cert999.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert999.rows cert_r2zzzzzzzzzzzzzk

theorem cert1009 : CongruentPoints1009.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzl : Rank2Cert1000.rows.all certR2 = true := rfl
theorem congruent1009 : ∀ x, x ∈ CongruentPoints1009.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1009.pts cert1009
theorem congruent_rank2zzzzzzzzzzzzzl : ∀ x, x ∈ Rank2Cert1000.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1000.rows cert_r2zzzzzzzzzzzzzl

theorem cert1010 : CongruentPoints1010.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzm : Rank2Cert1001.rows.all certR2 = true := rfl
theorem congruent1010 : ∀ x, x ∈ CongruentPoints1010.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1010.pts cert1010
theorem congruent_rank2zzzzzzzzzzzzzm : ∀ x, x ∈ Rank2Cert1001.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1001.rows cert_r2zzzzzzzzzzzzzm

theorem cert1011 : CongruentPoints1011.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzn : Rank2Cert1002.rows.all certR2 = true := rfl
theorem congruent1011 : ∀ x, x ∈ CongruentPoints1011.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1011.pts cert1011
theorem congruent_rank2zzzzzzzzzzzzzn : ∀ x, x ∈ Rank2Cert1002.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1002.rows cert_r2zzzzzzzzzzzzzn

theorem cert1012 : CongruentPoints1012.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzo : Rank2Cert1003.rows.all certR2 = true := rfl
theorem congruent1012 : ∀ x, x ∈ CongruentPoints1012.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1012.pts cert1012
theorem congruent_rank2zzzzzzzzzzzzzo : ∀ x, x ∈ Rank2Cert1003.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1003.rows cert_r2zzzzzzzzzzzzzo

theorem cert1013 : CongruentPoints1013.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzp : Rank2Cert1004.rows.all certR2 = true := rfl
theorem congruent1013 : ∀ x, x ∈ CongruentPoints1013.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1013.pts cert1013
theorem congruent_rank2zzzzzzzzzzzzzp : ∀ x, x ∈ Rank2Cert1004.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1004.rows cert_r2zzzzzzzzzzzzzp

theorem cert1014 : CongruentPoints1014.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzq : Rank2Cert1005.rows.all certR2 = true := rfl
theorem congruent1014 : ∀ x, x ∈ CongruentPoints1014.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1014.pts cert1014
theorem congruent_rank2zzzzzzzzzzzzzq : ∀ x, x ∈ Rank2Cert1005.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1005.rows cert_r2zzzzzzzzzzzzzq

theorem cert1015 : CongruentPoints1015.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzr : Rank2Cert1006.rows.all certR2 = true := rfl
theorem congruent1015 : ∀ x, x ∈ CongruentPoints1015.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1015.pts cert1015
theorem congruent_rank2zzzzzzzzzzzzzr : ∀ x, x ∈ Rank2Cert1006.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1006.rows cert_r2zzzzzzzzzzzzzr

theorem cert1016 : CongruentPoints1016.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzs : Rank2Cert1007.rows.all certR2 = true := rfl
theorem congruent1016 : ∀ x, x ∈ CongruentPoints1016.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1016.pts cert1016
theorem congruent_rank2zzzzzzzzzzzzzs : ∀ x, x ∈ Rank2Cert1007.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1007.rows cert_r2zzzzzzzzzzzzzs

theorem cert1017 : CongruentPoints1017.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzt : Rank2Cert1008.rows.all certR2 = true := rfl
theorem congruent1017 : ∀ x, x ∈ CongruentPoints1017.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1017.pts cert1017
theorem congruent_rank2zzzzzzzzzzzzzt : ∀ x, x ∈ Rank2Cert1008.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1008.rows cert_r2zzzzzzzzzzzzzt

theorem cert1018 : CongruentPoints1018.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzu : Rank2Cert1009.rows.all certR2 = true := rfl
theorem congruent1018 : ∀ x, x ∈ CongruentPoints1018.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1018.pts cert1018
theorem congruent_rank2zzzzzzzzzzzzzu : ∀ x, x ∈ Rank2Cert1009.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1009.rows cert_r2zzzzzzzzzzzzzu

theorem cert1019 : CongruentPoints1019.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzv : Rank2Cert1010.rows.all certR2 = true := rfl
theorem congruent1019 : ∀ x, x ∈ CongruentPoints1019.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1019.pts cert1019
theorem congruent_rank2zzzzzzzzzzzzzv : ∀ x, x ∈ Rank2Cert1010.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1010.rows cert_r2zzzzzzzzzzzzzv

theorem cert1020 : CongruentPoints1020.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzw : Rank2Cert1011.rows.all certR2 = true := rfl
theorem congruent1020 : ∀ x, x ∈ CongruentPoints1020.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1020.pts cert1020
theorem congruent_rank2zzzzzzzzzzzzzw : ∀ x, x ∈ Rank2Cert1011.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1011.rows cert_r2zzzzzzzzzzzzzw

theorem cert1021 : CongruentPoints1021.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzx : Rank2Cert1012.rows.all certR2 = true := rfl
theorem congruent1021 : ∀ x, x ∈ CongruentPoints1021.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1021.pts cert1021
theorem congruent_rank2zzzzzzzzzzzzzx : ∀ x, x ∈ Rank2Cert1012.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1012.rows cert_r2zzzzzzzzzzzzzx

theorem cert1022 : CongruentPoints1022.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzy : Rank2Cert1013.rows.all certR2 = true := rfl
theorem congruent1022 : ∀ x, x ∈ CongruentPoints1022.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1022.pts cert1022
theorem congruent_rank2zzzzzzzzzzzzzy : ∀ x, x ∈ Rank2Cert1013.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1013.rows cert_r2zzzzzzzzzzzzzy

theorem cert1023 : CongruentPoints1023.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzz : Rank2Cert1014.rows.all certR2 = true := rfl
theorem congruent1023 : ∀ x, x ∈ CongruentPoints1023.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1023.pts cert1023
theorem congruent_rank2zzzzzzzzzzzzzz : ∀ x, x ∈ Rank2Cert1014.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1014.rows cert_r2zzzzzzzzzzzzzz

theorem cert1024 : CongruentPoints1024.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzza : Rank2Cert1015.rows.all certR2 = true := rfl
theorem congruent1024 : ∀ x, x ∈ CongruentPoints1024.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1024.pts cert1024
theorem congruent_rank2zzzzzzzzzzzzzza : ∀ x, x ∈ Rank2Cert1015.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1015.rows cert_r2zzzzzzzzzzzzzza

theorem cert1025 : CongruentPoints1025.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzb : Rank2Cert1016.rows.all certR2 = true := rfl
theorem congruent1025 : ∀ x, x ∈ CongruentPoints1025.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1025.pts cert1025
theorem congruent_rank2zzzzzzzzzzzzzzb : ∀ x, x ∈ Rank2Cert1016.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1016.rows cert_r2zzzzzzzzzzzzzzb

theorem cert1026 : CongruentPoints1026.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzc : Rank2Cert1017.rows.all certR2 = true := rfl
theorem congruent1026 : ∀ x, x ∈ CongruentPoints1026.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1026.pts cert1026
theorem congruent_rank2zzzzzzzzzzzzzzc : ∀ x, x ∈ Rank2Cert1017.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1017.rows cert_r2zzzzzzzzzzzzzzc

theorem cert1027 : CongruentPoints1027.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzd : Rank2Cert1018.rows.all certR2 = true := rfl
theorem congruent1027 : ∀ x, x ∈ CongruentPoints1027.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1027.pts cert1027
theorem congruent_rank2zzzzzzzzzzzzzzd : ∀ x, x ∈ Rank2Cert1018.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1018.rows cert_r2zzzzzzzzzzzzzzd

theorem cert1028 : CongruentPoints1028.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzze : Rank2Cert1019.rows.all certR2 = true := rfl
theorem congruent1028 : ∀ x, x ∈ CongruentPoints1028.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1028.pts cert1028
theorem congruent_rank2zzzzzzzzzzzzzze : ∀ x, x ∈ Rank2Cert1019.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1019.rows cert_r2zzzzzzzzzzzzzze

theorem cert1029 : CongruentPoints1029.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzf : Rank2Cert1020.rows.all certR2 = true := rfl
theorem congruent1029 : ∀ x, x ∈ CongruentPoints1029.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1029.pts cert1029
theorem congruent_rank2zzzzzzzzzzzzzzf : ∀ x, x ∈ Rank2Cert1020.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1020.rows cert_r2zzzzzzzzzzzzzzf

theorem cert1030 : CongruentPoints1030.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzg : Rank2Cert1021.rows.all certR2 = true := rfl
theorem congruent1030 : ∀ x, x ∈ CongruentPoints1030.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1030.pts cert1030
theorem congruent_rank2zzzzzzzzzzzzzzg : ∀ x, x ∈ Rank2Cert1021.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1021.rows cert_r2zzzzzzzzzzzzzzg

theorem cert1031 : CongruentPoints1031.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzh : Rank2Cert1022.rows.all certR2 = true := rfl
theorem congruent1031 : ∀ x, x ∈ CongruentPoints1031.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1031.pts cert1031
theorem congruent_rank2zzzzzzzzzzzzzzh : ∀ x, x ∈ Rank2Cert1022.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1022.rows cert_r2zzzzzzzzzzzzzzh

theorem cert1032 : CongruentPoints1032.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzi : Rank2Cert1023.rows.all certR2 = true := rfl
theorem congruent1032 : ∀ x, x ∈ CongruentPoints1032.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1032.pts cert1032
theorem congruent_rank2zzzzzzzzzzzzzzi : ∀ x, x ∈ Rank2Cert1023.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1023.rows cert_r2zzzzzzzzzzzzzzi

theorem cert1033 : CongruentPoints1033.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzj : Rank2Cert1024.rows.all certR2 = true := rfl
theorem congruent1033 : ∀ x, x ∈ CongruentPoints1033.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1033.pts cert1033
theorem congruent_rank2zzzzzzzzzzzzzzj : ∀ x, x ∈ Rank2Cert1024.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1024.rows cert_r2zzzzzzzzzzzzzzj

theorem cert1034 : CongruentPoints1034.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzk : Rank2Cert1025.rows.all certR2 = true := rfl
theorem congruent1034 : ∀ x, x ∈ CongruentPoints1034.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1034.pts cert1034
theorem congruent_rank2zzzzzzzzzzzzzzk : ∀ x, x ∈ Rank2Cert1025.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1025.rows cert_r2zzzzzzzzzzzzzzk

theorem cert1035 : CongruentPoints1035.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzl : Rank2Cert1026.rows.all certR2 = true := rfl
theorem congruent1035 : ∀ x, x ∈ CongruentPoints1035.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1035.pts cert1035
theorem congruent_rank2zzzzzzzzzzzzzzl : ∀ x, x ∈ Rank2Cert1026.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1026.rows cert_r2zzzzzzzzzzzzzzl

theorem cert1036 : CongruentPoints1036.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzm : Rank2Cert1027.rows.all certR2 = true := rfl
theorem congruent1036 : ∀ x, x ∈ CongruentPoints1036.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1036.pts cert1036
theorem congruent_rank2zzzzzzzzzzzzzzm : ∀ x, x ∈ Rank2Cert1027.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1027.rows cert_r2zzzzzzzzzzzzzzm

theorem cert1037 : CongruentPoints1037.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzn : Rank2Cert1028.rows.all certR2 = true := rfl
theorem congruent1037 : ∀ x, x ∈ CongruentPoints1037.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1037.pts cert1037
theorem congruent_rank2zzzzzzzzzzzzzzn : ∀ x, x ∈ Rank2Cert1028.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1028.rows cert_r2zzzzzzzzzzzzzzn

theorem cert1038 : CongruentPoints1038.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzo : Rank2Cert1029.rows.all certR2 = true := rfl
theorem congruent1038 : ∀ x, x ∈ CongruentPoints1038.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1038.pts cert1038
theorem congruent_rank2zzzzzzzzzzzzzzo : ∀ x, x ∈ Rank2Cert1029.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1029.rows cert_r2zzzzzzzzzzzzzzo

theorem cert1039 : CongruentPoints1039.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzp : Rank2Cert1030.rows.all certR2 = true := rfl
theorem congruent1039 : ∀ x, x ∈ CongruentPoints1039.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1039.pts cert1039
theorem congruent_rank2zzzzzzzzzzzzzzp : ∀ x, x ∈ Rank2Cert1030.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1030.rows cert_r2zzzzzzzzzzzzzzp

theorem cert1040 : CongruentPoints1040.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzq : Rank2Cert1031.rows.all certR2 = true := rfl
theorem congruent1040 : ∀ x, x ∈ CongruentPoints1040.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1040.pts cert1040
theorem congruent_rank2zzzzzzzzzzzzzzq : ∀ x, x ∈ Rank2Cert1031.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1031.rows cert_r2zzzzzzzzzzzzzzq

theorem cert1041 : CongruentPoints1041.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzr : Rank2Cert1032.rows.all certR2 = true := rfl
theorem congruent1041 : ∀ x, x ∈ CongruentPoints1041.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1041.pts cert1041
theorem congruent_rank2zzzzzzzzzzzzzzr : ∀ x, x ∈ Rank2Cert1032.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1032.rows cert_r2zzzzzzzzzzzzzzr

theorem cert1042 : CongruentPoints1042.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzs : Rank2Cert1033.rows.all certR2 = true := rfl
theorem congruent1042 : ∀ x, x ∈ CongruentPoints1042.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1042.pts cert1042
theorem congruent_rank2zzzzzzzzzzzzzzs : ∀ x, x ∈ Rank2Cert1033.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1033.rows cert_r2zzzzzzzzzzzzzzs

theorem cert1043 : CongruentPoints1043.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzt : Rank2Cert1034.rows.all certR2 = true := rfl
theorem congruent1043 : ∀ x, x ∈ CongruentPoints1043.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1043.pts cert1043
theorem congruent_rank2zzzzzzzzzzzzzzt : ∀ x, x ∈ Rank2Cert1034.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1034.rows cert_r2zzzzzzzzzzzzzzt

theorem cert1044 : CongruentPoints1044.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzu : Rank2Cert1035.rows.all certR2 = true := rfl
theorem congruent1044 : ∀ x, x ∈ CongruentPoints1044.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1044.pts cert1044
theorem congruent_rank2zzzzzzzzzzzzzzu : ∀ x, x ∈ Rank2Cert1035.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1035.rows cert_r2zzzzzzzzzzzzzzu

theorem cert1045 : CongruentPoints1045.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzv : Rank2Cert1036.rows.all certR2 = true := rfl
theorem congruent1045 : ∀ x, x ∈ CongruentPoints1045.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1045.pts cert1045
theorem congruent_rank2zzzzzzzzzzzzzzv : ∀ x, x ∈ Rank2Cert1036.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1036.rows cert_r2zzzzzzzzzzzzzzv

theorem cert1046 : CongruentPoints1046.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzw : Rank2Cert1037.rows.all certR2 = true := rfl
theorem congruent1046 : ∀ x, x ∈ CongruentPoints1046.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1046.pts cert1046
theorem congruent_rank2zzzzzzzzzzzzzzw : ∀ x, x ∈ Rank2Cert1037.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1037.rows cert_r2zzzzzzzzzzzzzzw

theorem cert1047 : CongruentPoints1047.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzx : Rank2Cert1038.rows.all certR2 = true := rfl
theorem congruent1047 : ∀ x, x ∈ CongruentPoints1047.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1047.pts cert1047
theorem congruent_rank2zzzzzzzzzzzzzzx : ∀ x, x ∈ Rank2Cert1038.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1038.rows cert_r2zzzzzzzzzzzzzzx

theorem cert1048 : CongruentPoints1048.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzy : Rank2Cert1039.rows.all certR2 = true := rfl
theorem congruent1048 : ∀ x, x ∈ CongruentPoints1048.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1048.pts cert1048
theorem congruent_rank2zzzzzzzzzzzzzzy : ∀ x, x ∈ Rank2Cert1039.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1039.rows cert_r2zzzzzzzzzzzzzzy

theorem cert1049 : CongruentPoints1049.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzz : Rank2Cert1040.rows.all certR2 = true := rfl
theorem congruent1049 : ∀ x, x ∈ CongruentPoints1049.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1049.pts cert1049
theorem congruent_rank2zzzzzzzzzzzzzzz : ∀ x, x ∈ Rank2Cert1040.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1040.rows cert_r2zzzzzzzzzzzzzzz

theorem cert1050 : CongruentPoints1050.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzza : Rank2Cert1041.rows.all certR2 = true := rfl
theorem congruent1050 : ∀ x, x ∈ CongruentPoints1050.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1050.pts cert1050
theorem congruent_rank2zzzzzzzzzzzzzzza : ∀ x, x ∈ Rank2Cert1041.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1041.rows cert_r2zzzzzzzzzzzzzzza

theorem cert1051 : CongruentPoints1051.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzb : Rank2Cert1042.rows.all certR2 = true := rfl
theorem congruent1051 : ∀ x, x ∈ CongruentPoints1051.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1051.pts cert1051
theorem congruent_rank2zzzzzzzzzzzzzzzb : ∀ x, x ∈ Rank2Cert1042.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1042.rows cert_r2zzzzzzzzzzzzzzzb

theorem cert1052 : CongruentPoints1052.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzc : Rank2Cert1043.rows.all certR2 = true := rfl
theorem congruent1052 : ∀ x, x ∈ CongruentPoints1052.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1052.pts cert1052
theorem congruent_rank2zzzzzzzzzzzzzzzc : ∀ x, x ∈ Rank2Cert1043.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1043.rows cert_r2zzzzzzzzzzzzzzzc

theorem cert1053 : CongruentPoints1053.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzd : Rank2Cert1044.rows.all certR2 = true := rfl
theorem congruent1053 : ∀ x, x ∈ CongruentPoints1053.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1053.pts cert1053
theorem congruent_rank2zzzzzzzzzzzzzzzd : ∀ x, x ∈ Rank2Cert1044.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1044.rows cert_r2zzzzzzzzzzzzzzzd

theorem cert1054 : CongruentPoints1054.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzze : Rank2Cert1045.rows.all certR2 = true := rfl
theorem congruent1054 : ∀ x, x ∈ CongruentPoints1054.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1054.pts cert1054
theorem congruent_rank2zzzzzzzzzzzzzzze : ∀ x, x ∈ Rank2Cert1045.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1045.rows cert_r2zzzzzzzzzzzzzzze

theorem cert1055 : CongruentPoints1055.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzf : Rank2Cert1046.rows.all certR2 = true := rfl
theorem congruent1055 : ∀ x, x ∈ CongruentPoints1055.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1055.pts cert1055
theorem congruent_rank2zzzzzzzzzzzzzzzf : ∀ x, x ∈ Rank2Cert1046.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1046.rows cert_r2zzzzzzzzzzzzzzzf

theorem cert1056 : CongruentPoints1056.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzg : Rank2Cert1047.rows.all certR2 = true := rfl
theorem congruent1056 : ∀ x, x ∈ CongruentPoints1056.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1056.pts cert1056
theorem congruent_rank2zzzzzzzzzzzzzzzg : ∀ x, x ∈ Rank2Cert1047.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1047.rows cert_r2zzzzzzzzzzzzzzzg

theorem cert1057 : CongruentPoints1057.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzh : Rank2Cert1048.rows.all certR2 = true := rfl
theorem congruent1057 : ∀ x, x ∈ CongruentPoints1057.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1057.pts cert1057
theorem congruent_rank2zzzzzzzzzzzzzzzh : ∀ x, x ∈ Rank2Cert1048.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1048.rows cert_r2zzzzzzzzzzzzzzzh

theorem cert1058 : CongruentPoints1058.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzi : Rank2Cert1049.rows.all certR2 = true := rfl
theorem congruent1058 : ∀ x, x ∈ CongruentPoints1058.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1058.pts cert1058
theorem congruent_rank2zzzzzzzzzzzzzzzi : ∀ x, x ∈ Rank2Cert1049.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1049.rows cert_r2zzzzzzzzzzzzzzzi

theorem cert1059 : CongruentPoints1059.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzj : Rank2Cert1050.rows.all certR2 = true := rfl
theorem congruent1059 : ∀ x, x ∈ CongruentPoints1059.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1059.pts cert1059
theorem congruent_rank2zzzzzzzzzzzzzzzj : ∀ x, x ∈ Rank2Cert1050.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1050.rows cert_r2zzzzzzzzzzzzzzzj

theorem cert1060 : CongruentPoints1060.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzk : Rank2Cert1051.rows.all certR2 = true := rfl
theorem congruent1060 : ∀ x, x ∈ CongruentPoints1060.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1060.pts cert1060
theorem congruent_rank2zzzzzzzzzzzzzzzk : ∀ x, x ∈ Rank2Cert1051.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1051.rows cert_r2zzzzzzzzzzzzzzzk

theorem cert1061 : CongruentPoints1061.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzl : Rank2Cert1052.rows.all certR2 = true := rfl
theorem congruent1061 : ∀ x, x ∈ CongruentPoints1061.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1061.pts cert1061
theorem congruent_rank2zzzzzzzzzzzzzzzl : ∀ x, x ∈ Rank2Cert1052.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1052.rows cert_r2zzzzzzzzzzzzzzzl

theorem cert1062 : CongruentPoints1062.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzm : Rank2Cert1053.rows.all certR2 = true := rfl
theorem congruent1062 : ∀ x, x ∈ CongruentPoints1062.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1062.pts cert1062
theorem congruent_rank2zzzzzzzzzzzzzzzm : ∀ x, x ∈ Rank2Cert1053.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1053.rows cert_r2zzzzzzzzzzzzzzzm

theorem cert1063 : CongruentPoints1063.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzn : Rank2Cert1054.rows.all certR2 = true := rfl
theorem congruent1063 : ∀ x, x ∈ CongruentPoints1063.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1063.pts cert1063
theorem congruent_rank2zzzzzzzzzzzzzzzn : ∀ x, x ∈ Rank2Cert1054.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1054.rows cert_r2zzzzzzzzzzzzzzzn

theorem cert1064 : CongruentPoints1064.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzo : Rank2Cert1055.rows.all certR2 = true := rfl
theorem congruent1064 : ∀ x, x ∈ CongruentPoints1064.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1064.pts cert1064
theorem congruent_rank2zzzzzzzzzzzzzzzo : ∀ x, x ∈ Rank2Cert1055.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1055.rows cert_r2zzzzzzzzzzzzzzzo

theorem cert1065 : CongruentPoints1065.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzp : Rank2Cert1056.rows.all certR2 = true := rfl
theorem congruent1065 : ∀ x, x ∈ CongruentPoints1065.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1065.pts cert1065
theorem congruent_rank2zzzzzzzzzzzzzzzp : ∀ x, x ∈ Rank2Cert1056.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1056.rows cert_r2zzzzzzzzzzzzzzzp

theorem cert1066 : CongruentPoints1066.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzq : Rank2Cert1057.rows.all certR2 = true := rfl
theorem congruent1066 : ∀ x, x ∈ CongruentPoints1066.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1066.pts cert1066
theorem congruent_rank2zzzzzzzzzzzzzzzq : ∀ x, x ∈ Rank2Cert1057.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1057.rows cert_r2zzzzzzzzzzzzzzzq

theorem cert1067 : CongruentPoints1067.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzr : Rank2Cert1058.rows.all certR2 = true := rfl
theorem congruent1067 : ∀ x, x ∈ CongruentPoints1067.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1067.pts cert1067
theorem congruent_rank2zzzzzzzzzzzzzzzr : ∀ x, x ∈ Rank2Cert1058.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1058.rows cert_r2zzzzzzzzzzzzzzzr

theorem cert1068 : CongruentPoints1068.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzs : Rank2Cert1059.rows.all certR2 = true := rfl
theorem congruent1068 : ∀ x, x ∈ CongruentPoints1068.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1068.pts cert1068
theorem congruent_rank2zzzzzzzzzzzzzzzs : ∀ x, x ∈ Rank2Cert1059.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1059.rows cert_r2zzzzzzzzzzzzzzzs

theorem cert1069 : CongruentPoints1069.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzt : Rank2Cert1060.rows.all certR2 = true := rfl
theorem congruent1069 : ∀ x, x ∈ CongruentPoints1069.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1069.pts cert1069
theorem congruent_rank2zzzzzzzzzzzzzzzt : ∀ x, x ∈ Rank2Cert1060.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1060.rows cert_r2zzzzzzzzzzzzzzzt

theorem cert1070 : CongruentPoints1070.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzu : Rank2Cert1061.rows.all certR2 = true := rfl
theorem congruent1070 : ∀ x, x ∈ CongruentPoints1070.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1070.pts cert1070
theorem congruent_rank2zzzzzzzzzzzzzzzu : ∀ x, x ∈ Rank2Cert1061.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1061.rows cert_r2zzzzzzzzzzzzzzzu

theorem cert1071 : CongruentPoints1071.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzv : Rank2Cert1062.rows.all certR2 = true := rfl
theorem congruent1071 : ∀ x, x ∈ CongruentPoints1071.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1071.pts cert1071
theorem congruent_rank2zzzzzzzzzzzzzzzv : ∀ x, x ∈ Rank2Cert1062.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1062.rows cert_r2zzzzzzzzzzzzzzzv

theorem cert1072 : CongruentPoints1072.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzw : Rank2Cert1063.rows.all certR2 = true := rfl
theorem congruent1072 : ∀ x, x ∈ CongruentPoints1072.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1072.pts cert1072
theorem congruent_rank2zzzzzzzzzzzzzzzw : ∀ x, x ∈ Rank2Cert1063.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1063.rows cert_r2zzzzzzzzzzzzzzzw

theorem cert1073 : CongruentPoints1073.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzx : Rank2Cert1064.rows.all certR2 = true := rfl
theorem congruent1073 : ∀ x, x ∈ CongruentPoints1073.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1073.pts cert1073
theorem congruent_rank2zzzzzzzzzzzzzzzx : ∀ x, x ∈ Rank2Cert1064.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1064.rows cert_r2zzzzzzzzzzzzzzzx

theorem cert1074 : CongruentPoints1074.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzy : Rank2Cert1065.rows.all certR2 = true := rfl
theorem congruent1074 : ∀ x, x ∈ CongruentPoints1074.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1074.pts cert1074
theorem congruent_rank2zzzzzzzzzzzzzzzy : ∀ x, x ∈ Rank2Cert1065.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1065.rows cert_r2zzzzzzzzzzzzzzzy

theorem cert1075 : CongruentPoints1075.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzz : Rank2Cert1066.rows.all certR2 = true := rfl
theorem congruent1075 : ∀ x, x ∈ CongruentPoints1075.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1075.pts cert1075
theorem congruent_rank2zzzzzzzzzzzzzzzz : ∀ x, x ∈ Rank2Cert1066.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1066.rows cert_r2zzzzzzzzzzzzzzzz

theorem cert1076 : CongruentPoints1076.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzza : Rank2Cert1067.rows.all certR2 = true := rfl
theorem congruent1076 : ∀ x, x ∈ CongruentPoints1076.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1076.pts cert1076
theorem congruent_rank2zzzzzzzzzzzzzzzza : ∀ x, x ∈ Rank2Cert1067.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1067.rows cert_r2zzzzzzzzzzzzzzzza

theorem cert1077 : CongruentPoints1077.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzb : Rank2Cert1068.rows.all certR2 = true := rfl
theorem congruent1077 : ∀ x, x ∈ CongruentPoints1077.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1077.pts cert1077
theorem congruent_rank2zzzzzzzzzzzzzzzzb : ∀ x, x ∈ Rank2Cert1068.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1068.rows cert_r2zzzzzzzzzzzzzzzzb

theorem cert1078 : CongruentPoints1078.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzc : Rank2Cert1069.rows.all certR2 = true := rfl
theorem congruent1078 : ∀ x, x ∈ CongruentPoints1078.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1078.pts cert1078
theorem congruent_rank2zzzzzzzzzzzzzzzzc : ∀ x, x ∈ Rank2Cert1069.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1069.rows cert_r2zzzzzzzzzzzzzzzzc

theorem cert1079 : CongruentPoints1079.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzd : Rank2Cert1070.rows.all certR2 = true := rfl
theorem congruent1079 : ∀ x, x ∈ CongruentPoints1079.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1079.pts cert1079
theorem congruent_rank2zzzzzzzzzzzzzzzzd : ∀ x, x ∈ Rank2Cert1070.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1070.rows cert_r2zzzzzzzzzzzzzzzzd

theorem cert1080 : CongruentPoints1080.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzze : Rank2Cert1071.rows.all certR2 = true := rfl
theorem congruent1080 : ∀ x, x ∈ CongruentPoints1080.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1080.pts cert1080
theorem congruent_rank2zzzzzzzzzzzzzzzze : ∀ x, x ∈ Rank2Cert1071.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1071.rows cert_r2zzzzzzzzzzzzzzzze

theorem cert1081 : CongruentPoints1081.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzf : Rank2Cert1072.rows.all certR2 = true := rfl
theorem congruent1081 : ∀ x, x ∈ CongruentPoints1081.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1081.pts cert1081
theorem congruent_rank2zzzzzzzzzzzzzzzzf : ∀ x, x ∈ Rank2Cert1072.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1072.rows cert_r2zzzzzzzzzzzzzzzzf

theorem cert1082 : CongruentPoints1082.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzg : Rank2Cert1073.rows.all certR2 = true := rfl
theorem congruent1082 : ∀ x, x ∈ CongruentPoints1082.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1082.pts cert1082
theorem congruent_rank2zzzzzzzzzzzzzzzzg : ∀ x, x ∈ Rank2Cert1073.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1073.rows cert_r2zzzzzzzzzzzzzzzzg

theorem cert1083 : CongruentPoints1083.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzh : Rank2Cert1074.rows.all certR2 = true := rfl
theorem congruent1083 : ∀ x, x ∈ CongruentPoints1083.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1083.pts cert1083
theorem congruent_rank2zzzzzzzzzzzzzzzzh : ∀ x, x ∈ Rank2Cert1074.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1074.rows cert_r2zzzzzzzzzzzzzzzzh

theorem cert1084 : CongruentPoints1084.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzi : Rank2Cert1075.rows.all certR2 = true := rfl
theorem congruent1084 : ∀ x, x ∈ CongruentPoints1084.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1084.pts cert1084
theorem congruent_rank2zzzzzzzzzzzzzzzzi : ∀ x, x ∈ Rank2Cert1075.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1075.rows cert_r2zzzzzzzzzzzzzzzzi

theorem cert1085 : CongruentPoints1085.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzj : Rank2Cert1076.rows.all certR2 = true := rfl
theorem congruent1085 : ∀ x, x ∈ CongruentPoints1085.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1085.pts cert1085
theorem congruent_rank2zzzzzzzzzzzzzzzzj : ∀ x, x ∈ Rank2Cert1076.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1076.rows cert_r2zzzzzzzzzzzzzzzzj

theorem cert1086 : CongruentPoints1086.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzk : Rank2Cert1077.rows.all certR2 = true := rfl
theorem congruent1086 : ∀ x, x ∈ CongruentPoints1086.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1086.pts cert1086
theorem congruent_rank2zzzzzzzzzzzzzzzzk : ∀ x, x ∈ Rank2Cert1077.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1077.rows cert_r2zzzzzzzzzzzzzzzzk

theorem cert1087 : CongruentPoints1087.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzl : Rank2Cert1078.rows.all certR2 = true := rfl
theorem congruent1087 : ∀ x, x ∈ CongruentPoints1087.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1087.pts cert1087
theorem congruent_rank2zzzzzzzzzzzzzzzzl : ∀ x, x ∈ Rank2Cert1078.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1078.rows cert_r2zzzzzzzzzzzzzzzzl

theorem cert1088 : CongruentPoints1088.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzm : Rank2Cert1079.rows.all certR2 = true := rfl
theorem congruent1088 : ∀ x, x ∈ CongruentPoints1088.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1088.pts cert1088
theorem congruent_rank2zzzzzzzzzzzzzzzzm : ∀ x, x ∈ Rank2Cert1079.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1079.rows cert_r2zzzzzzzzzzzzzzzzm

theorem cert1089 : CongruentPoints1089.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzn : Rank2Cert1080.rows.all certR2 = true := rfl
theorem congruent1089 : ∀ x, x ∈ CongruentPoints1089.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1089.pts cert1089
theorem congruent_rank2zzzzzzzzzzzzzzzzn : ∀ x, x ∈ Rank2Cert1080.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1080.rows cert_r2zzzzzzzzzzzzzzzzn

theorem cert1090 : CongruentPoints1090.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzo : Rank2Cert1081.rows.all certR2 = true := rfl
theorem congruent1090 : ∀ x, x ∈ CongruentPoints1090.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1090.pts cert1090
theorem congruent_rank2zzzzzzzzzzzzzzzzo : ∀ x, x ∈ Rank2Cert1081.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1081.rows cert_r2zzzzzzzzzzzzzzzzo

theorem cert1091 : CongruentPoints1091.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzp : Rank2Cert1082.rows.all certR2 = true := rfl
theorem congruent1091 : ∀ x, x ∈ CongruentPoints1091.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1091.pts cert1091
theorem congruent_rank2zzzzzzzzzzzzzzzzp : ∀ x, x ∈ Rank2Cert1082.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1082.rows cert_r2zzzzzzzzzzzzzzzzp

theorem cert1092 : CongruentPoints1092.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzq : Rank2Cert1083.rows.all certR2 = true := rfl
theorem congruent1092 : ∀ x, x ∈ CongruentPoints1092.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1092.pts cert1092
theorem congruent_rank2zzzzzzzzzzzzzzzzq : ∀ x, x ∈ Rank2Cert1083.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1083.rows cert_r2zzzzzzzzzzzzzzzzq

theorem cert1093 : CongruentPoints1093.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzr : Rank2Cert1084.rows.all certR2 = true := rfl
theorem congruent1093 : ∀ x, x ∈ CongruentPoints1093.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1093.pts cert1093
theorem congruent_rank2zzzzzzzzzzzzzzzzr : ∀ x, x ∈ Rank2Cert1084.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1084.rows cert_r2zzzzzzzzzzzzzzzzr

theorem cert1094 : CongruentPoints1094.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzs : Rank2Cert1085.rows.all certR2 = true := rfl
theorem congruent1094 : ∀ x, x ∈ CongruentPoints1094.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1094.pts cert1094
theorem congruent_rank2zzzzzzzzzzzzzzzzs : ∀ x, x ∈ Rank2Cert1085.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1085.rows cert_r2zzzzzzzzzzzzzzzzs

theorem cert1095 : CongruentPoints1095.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzt : Rank2Cert1086.rows.all certR2 = true := rfl
theorem congruent1095 : ∀ x, x ∈ CongruentPoints1095.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1095.pts cert1095
theorem congruent_rank2zzzzzzzzzzzzzzzzt : ∀ x, x ∈ Rank2Cert1086.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1086.rows cert_r2zzzzzzzzzzzzzzzzt

theorem cert1096 : CongruentPoints1096.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzza : Rank2Cert1087.rows.all certR2 = true := rfl
theorem congruent1096 : ∀ x, x ∈ CongruentPoints1096.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1096.pts cert1096
theorem congruent_rank2zzzzzzzzzzzzzzzzza : ∀ x, x ∈ Rank2Cert1087.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1087.rows cert_r2zzzzzzzzzzzzzzzzza

theorem cert1097 : CongruentPoints1097.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzb : Rank2Cert1088.rows.all certR2 = true := rfl
theorem congruent1097 : ∀ x, x ∈ CongruentPoints1097.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1097.pts cert1097
theorem congruent_rank2zzzzzzzzzzzzzzzzzb : ∀ x, x ∈ Rank2Cert1088.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1088.rows cert_r2zzzzzzzzzzzzzzzzzb

theorem cert1098 : CongruentPoints1098.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzc : Rank2Cert1089.rows.all certR2 = true := rfl
theorem congruent1098 : ∀ x, x ∈ CongruentPoints1098.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1098.pts cert1098
theorem congruent_rank2zzzzzzzzzzzzzzzzzc : ∀ x, x ∈ Rank2Cert1089.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1089.rows cert_r2zzzzzzzzzzzzzzzzzc

theorem cert1099 : CongruentPoints1099.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzd : Rank2Cert1090.rows.all certR2 = true := rfl
theorem congruent1099 : ∀ x, x ∈ CongruentPoints1099.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1099.pts cert1099
theorem congruent_rank2zzzzzzzzzzzzzzzzzd : ∀ x, x ∈ Rank2Cert1090.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1090.rows cert_r2zzzzzzzzzzzzzzzzzd

theorem cert1100 : CongruentPoints1100.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzze : Rank2Cert1091.rows.all certR2 = true := rfl
theorem congruent1100 : ∀ x, x ∈ CongruentPoints1100.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1100.pts cert1100
theorem congruent_rank2zzzzzzzzzzzzzzzzze : ∀ x, x ∈ Rank2Cert1091.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1091.rows cert_r2zzzzzzzzzzzzzzzzze

theorem cert1101 : CongruentPoints1101.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzf : Rank2Cert1092.rows.all certR2 = true := rfl
theorem congruent1101 : ∀ x, x ∈ CongruentPoints1101.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1101.pts cert1101
theorem congruent_rank2zzzzzzzzzzzzzzzzzf : ∀ x, x ∈ Rank2Cert1092.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1092.rows cert_r2zzzzzzzzzzzzzzzzzf

theorem cert1102 : CongruentPoints1102.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzg : Rank2Cert1093.rows.all certR2 = true := rfl
theorem congruent1102 : ∀ x, x ∈ CongruentPoints1102.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1102.pts cert1102
theorem congruent_rank2zzzzzzzzzzzzzzzzzg : ∀ x, x ∈ Rank2Cert1093.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1093.rows cert_r2zzzzzzzzzzzzzzzzzg

theorem cert1103 : CongruentPoints1103.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzh : Rank2Cert1094.rows.all certR2 = true := rfl
theorem congruent1103 : ∀ x, x ∈ CongruentPoints1103.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1103.pts cert1103
theorem congruent_rank2zzzzzzzzzzzzzzzzzh : ∀ x, x ∈ Rank2Cert1094.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1094.rows cert_r2zzzzzzzzzzzzzzzzzh

theorem cert1104 : CongruentPoints1104.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzi : Rank2Cert1095.rows.all certR2 = true := rfl
theorem congruent1104 : ∀ x, x ∈ CongruentPoints1104.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1104.pts cert1104
theorem congruent_rank2zzzzzzzzzzzzzzzzzi : ∀ x, x ∈ Rank2Cert1095.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1095.rows cert_r2zzzzzzzzzzzzzzzzzi

theorem cert1105 : CongruentPoints1105.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzj : Rank2Cert1096.rows.all certR2 = true := rfl
theorem congruent1105 : ∀ x, x ∈ CongruentPoints1105.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1105.pts cert1105
theorem congruent_rank2zzzzzzzzzzzzzzzzzj : ∀ x, x ∈ Rank2Cert1096.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1096.rows cert_r2zzzzzzzzzzzzzzzzzj

theorem cert1106 : CongruentPoints1106.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzk : Rank2Cert1097.rows.all certR2 = true := rfl
theorem congruent1106 : ∀ x, x ∈ CongruentPoints1106.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1106.pts cert1106
theorem congruent_rank2zzzzzzzzzzzzzzzzzk : ∀ x, x ∈ Rank2Cert1097.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1097.rows cert_r2zzzzzzzzzzzzzzzzzk

theorem cert1107 : CongruentPoints1107.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzl : Rank2Cert1098.rows.all certR2 = true := rfl
theorem congruent1107 : ∀ x, x ∈ CongruentPoints1107.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1107.pts cert1107
theorem congruent_rank2zzzzzzzzzzzzzzzzzl : ∀ x, x ∈ Rank2Cert1098.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1098.rows cert_r2zzzzzzzzzzzzzzzzzl

theorem cert1108 : CongruentPoints1108.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzm : Rank2Cert1099.rows.all certR2 = true := rfl
theorem congruent1108 : ∀ x, x ∈ CongruentPoints1108.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1108.pts cert1108
theorem congruent_rank2zzzzzzzzzzzzzzzzzm : ∀ x, x ∈ Rank2Cert1099.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1099.rows cert_r2zzzzzzzzzzzzzzzzzm

theorem cert1109 : CongruentPoints1109.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzn : Rank2Cert1100.rows.all certR2 = true := rfl
theorem congruent1109 : ∀ x, x ∈ CongruentPoints1109.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1109.pts cert1109
theorem congruent_rank2zzzzzzzzzzzzzzzzzn : ∀ x, x ∈ Rank2Cert1100.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1100.rows cert_r2zzzzzzzzzzzzzzzzzn

theorem cert1110 : CongruentPoints1110.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzo : Rank2Cert1101.rows.all certR2 = true := rfl
theorem congruent1110 : ∀ x, x ∈ CongruentPoints1110.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1110.pts cert1110
theorem congruent_rank2zzzzzzzzzzzzzzzzzo : ∀ x, x ∈ Rank2Cert1101.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1101.rows cert_r2zzzzzzzzzzzzzzzzzo

theorem cert1111 : CongruentPoints1111.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzp : Rank2Cert1102.rows.all certR2 = true := rfl
theorem congruent1111 : ∀ x, x ∈ CongruentPoints1111.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1111.pts cert1111
theorem congruent_rank2zzzzzzzzzzzzzzzzzp : ∀ x, x ∈ Rank2Cert1102.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1102.rows cert_r2zzzzzzzzzzzzzzzzzp

theorem cert1112 : CongruentPoints1112.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzq : Rank2Cert1103.rows.all certR2 = true := rfl
theorem congruent1112 : ∀ x, x ∈ CongruentPoints1112.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1112.pts cert1112
theorem congruent_rank2zzzzzzzzzzzzzzzzzq : ∀ x, x ∈ Rank2Cert1103.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1103.rows cert_r2zzzzzzzzzzzzzzzzzq

theorem cert1113 : CongruentPoints1113.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzr : Rank2Cert1104.rows.all certR2 = true := rfl
theorem congruent1113 : ∀ x, x ∈ CongruentPoints1113.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1113.pts cert1113
theorem congruent_rank2zzzzzzzzzzzzzzzzzr : ∀ x, x ∈ Rank2Cert1104.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1104.rows cert_r2zzzzzzzzzzzzzzzzzr

theorem cert1114 : CongruentPoints1114.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzs : Rank2Cert1105.rows.all certR2 = true := rfl
theorem congruent1114 : ∀ x, x ∈ CongruentPoints1114.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1114.pts cert1114
theorem congruent_rank2zzzzzzzzzzzzzzzzzs : ∀ x, x ∈ Rank2Cert1105.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1105.rows cert_r2zzzzzzzzzzzzzzzzzs

theorem cert1115 : CongruentPoints1115.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzt : Rank2Cert1106.rows.all certR2 = true := rfl
theorem congruent1115 : ∀ x, x ∈ CongruentPoints1115.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1115.pts cert1115
theorem congruent_rank2zzzzzzzzzzzzzzzzzt : ∀ x, x ∈ Rank2Cert1106.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1106.rows cert_r2zzzzzzzzzzzzzzzzzt

theorem cert1116 : CongruentPoints1116.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzu : Rank2Cert1107.rows.all certR2 = true := rfl
theorem congruent1116 : ∀ x, x ∈ CongruentPoints1116.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1116.pts cert1116
theorem congruent_rank2zzzzzzzzzzzzzzzzzu : ∀ x, x ∈ Rank2Cert1107.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1107.rows cert_r2zzzzzzzzzzzzzzzzzu

theorem cert1117 : CongruentPoints1117.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzv : Rank2Cert1108.rows.all certR2 = true := rfl
theorem congruent1117 : ∀ x, x ∈ CongruentPoints1117.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1117.pts cert1117
theorem congruent_rank2zzzzzzzzzzzzzzzzzv : ∀ x, x ∈ Rank2Cert1108.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1108.rows cert_r2zzzzzzzzzzzzzzzzzv

theorem cert1118 : CongruentPoints1118.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzw : Rank2Cert1109.rows.all certR2 = true := rfl
theorem congruent1118 : ∀ x, x ∈ CongruentPoints1118.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1118.pts cert1118
theorem congruent_rank2zzzzzzzzzzzzzzzzzw : ∀ x, x ∈ Rank2Cert1109.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1109.rows cert_r2zzzzzzzzzzzzzzzzzw

theorem cert1119 : CongruentPoints1119.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzx : Rank2Cert1110.rows.all certR2 = true := rfl
theorem congruent1119 : ∀ x, x ∈ CongruentPoints1119.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1119.pts cert1119
theorem congruent_rank2zzzzzzzzzzzzzzzzzx : ∀ x, x ∈ Rank2Cert1110.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1110.rows cert_r2zzzzzzzzzzzzzzzzzx

theorem cert1120 : CongruentPoints1120.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzy : Rank2Cert1111.rows.all certR2 = true := rfl
theorem congruent1120 : ∀ x, x ∈ CongruentPoints1120.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1120.pts cert1120
theorem congruent_rank2zzzzzzzzzzzzzzzzzy : ∀ x, x ∈ Rank2Cert1111.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1111.rows cert_r2zzzzzzzzzzzzzzzzzy

theorem cert1121 : CongruentPoints1121.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzz : Rank2Cert1112.rows.all certR2 = true := rfl
theorem congruent1121 : ∀ x, x ∈ CongruentPoints1121.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1121.pts cert1121
theorem congruent_rank2zzzzzzzzzzzzzzzzzz : ∀ x, x ∈ Rank2Cert1112.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1112.rows cert_r2zzzzzzzzzzzzzzzzzz

theorem cert1122 : CongruentPoints1122.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzza : Rank2Cert1113.rows.all certR2 = true := rfl
theorem congruent1122 : ∀ x, x ∈ CongruentPoints1122.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1122.pts cert1122
theorem congruent_rank2zzzzzzzzzzzzzzzzzza : ∀ x, x ∈ Rank2Cert1113.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1113.rows cert_r2zzzzzzzzzzzzzzzzzza

theorem cert1123 : CongruentPoints1123.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzb : Rank2Cert1114.rows.all certR2 = true := rfl
theorem congruent1123 : ∀ x, x ∈ CongruentPoints1123.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1123.pts cert1123
theorem congruent_rank2zzzzzzzzzzzzzzzzzzb : ∀ x, x ∈ Rank2Cert1114.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1114.rows cert_r2zzzzzzzzzzzzzzzzzzb

theorem cert1124 : CongruentPoints1124.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzc : Rank2Cert1115.rows.all certR2 = true := rfl
theorem congruent1124 : ∀ x, x ∈ CongruentPoints1124.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1124.pts cert1124
theorem congruent_rank2zzzzzzzzzzzzzzzzzzc : ∀ x, x ∈ Rank2Cert1115.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1115.rows cert_r2zzzzzzzzzzzzzzzzzzc

theorem cert1125 : CongruentPoints1125.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzd : Rank2Cert1116.rows.all certR2 = true := rfl
theorem congruent1125 : ∀ x, x ∈ CongruentPoints1125.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1125.pts cert1125
theorem congruent_rank2zzzzzzzzzzzzzzzzzzd : ∀ x, x ∈ Rank2Cert1116.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1116.rows cert_r2zzzzzzzzzzzzzzzzzzd

theorem cert1126 : CongruentPoints1126.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzze : Rank2Cert1117.rows.all certR2 = true := rfl
theorem congruent1126 : ∀ x, x ∈ CongruentPoints1126.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1126.pts cert1126
theorem congruent_rank2zzzzzzzzzzzzzzzzzze : ∀ x, x ∈ Rank2Cert1117.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1117.rows cert_r2zzzzzzzzzzzzzzzzzze

theorem cert1127 : CongruentPoints1127.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzf : Rank2Cert1118.rows.all certR2 = true := rfl
theorem congruent1127 : ∀ x, x ∈ CongruentPoints1127.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1127.pts cert1127
theorem congruent_rank2zzzzzzzzzzzzzzzzzzf : ∀ x, x ∈ Rank2Cert1118.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1118.rows cert_r2zzzzzzzzzzzzzzzzzzf

theorem cert1128 : CongruentPoints1128.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzg : Rank2Cert1119.rows.all certR2 = true := rfl
theorem congruent1128 : ∀ x, x ∈ CongruentPoints1128.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1128.pts cert1128
theorem congruent_rank2zzzzzzzzzzzzzzzzzzg : ∀ x, x ∈ Rank2Cert1119.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1119.rows cert_r2zzzzzzzzzzzzzzzzzzg

theorem cert1129 : CongruentPoints1129.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzh : Rank2Cert1120.rows.all certR2 = true := rfl
theorem congruent1129 : ∀ x, x ∈ CongruentPoints1129.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1129.pts cert1129
theorem congruent_rank2zzzzzzzzzzzzzzzzzzh : ∀ x, x ∈ Rank2Cert1120.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1120.rows cert_r2zzzzzzzzzzzzzzzzzzh

theorem cert1130 : CongruentPoints1130.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzi : Rank2Cert1121.rows.all certR2 = true := rfl
theorem congruent1130 : ∀ x, x ∈ CongruentPoints1130.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1130.pts cert1130
theorem congruent_rank2zzzzzzzzzzzzzzzzzzi : ∀ x, x ∈ Rank2Cert1121.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1121.rows cert_r2zzzzzzzzzzzzzzzzzzi

theorem cert1131 : CongruentPoints1131.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzj : Rank2Cert1122.rows.all certR2 = true := rfl
theorem congruent1131 : ∀ x, x ∈ CongruentPoints1131.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1131.pts cert1131
theorem congruent_rank2zzzzzzzzzzzzzzzzzzj : ∀ x, x ∈ Rank2Cert1122.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1122.rows cert_r2zzzzzzzzzzzzzzzzzzj

theorem cert1132 : CongruentPoints1132.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzk : Rank2Cert1123.rows.all certR2 = true := rfl
theorem congruent1132 : ∀ x, x ∈ CongruentPoints1132.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1132.pts cert1132
theorem congruent_rank2zzzzzzzzzzzzzzzzzzk : ∀ x, x ∈ Rank2Cert1123.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1123.rows cert_r2zzzzzzzzzzzzzzzzzzk

theorem cert1133 : CongruentPoints1133.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzl : Rank2Cert1124.rows.all certR2 = true := rfl
theorem congruent1133 : ∀ x, x ∈ CongruentPoints1133.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1133.pts cert1133
theorem congruent_rank2zzzzzzzzzzzzzzzzzzl : ∀ x, x ∈ Rank2Cert1124.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1124.rows cert_r2zzzzzzzzzzzzzzzzzzl

theorem cert1134 : CongruentPoints1134.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzm : Rank2Cert1125.rows.all certR2 = true := rfl
theorem congruent1134 : ∀ x, x ∈ CongruentPoints1134.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1134.pts cert1134
theorem congruent_rank2zzzzzzzzzzzzzzzzzzm : ∀ x, x ∈ Rank2Cert1125.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1125.rows cert_r2zzzzzzzzzzzzzzzzzzm

theorem cert1135 : CongruentPoints1135.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzn : Rank2Cert1126.rows.all certR2 = true := rfl
theorem congruent1135 : ∀ x, x ∈ CongruentPoints1135.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1135.pts cert1135
theorem congruent_rank2zzzzzzzzzzzzzzzzzzn : ∀ x, x ∈ Rank2Cert1126.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1126.rows cert_r2zzzzzzzzzzzzzzzzzzn

theorem cert1136 : CongruentPoints1136.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzo : Rank2Cert1127.rows.all certR2 = true := rfl
theorem congruent1136 : ∀ x, x ∈ CongruentPoints1136.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1136.pts cert1136
theorem congruent_rank2zzzzzzzzzzzzzzzzzzo : ∀ x, x ∈ Rank2Cert1127.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1127.rows cert_r2zzzzzzzzzzzzzzzzzzo

theorem cert1137 : CongruentPoints1137.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzp : Rank2Cert1128.rows.all certR2 = true := rfl
theorem congruent1137 : ∀ x, x ∈ CongruentPoints1137.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1137.pts cert1137
theorem congruent_rank2zzzzzzzzzzzzzzzzzzp : ∀ x, x ∈ Rank2Cert1128.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1128.rows cert_r2zzzzzzzzzzzzzzzzzzp

theorem cert1138 : CongruentPoints1138.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzq : Rank2Cert1129.rows.all certR2 = true := rfl
theorem congruent1138 : ∀ x, x ∈ CongruentPoints1138.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1138.pts cert1138
theorem congruent_rank2zzzzzzzzzzzzzzzzzzq : ∀ x, x ∈ Rank2Cert1129.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1129.rows cert_r2zzzzzzzzzzzzzzzzzzq

theorem cert1139 : CongruentPoints1139.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzr : Rank2Cert1130.rows.all certR2 = true := rfl
theorem congruent1139 : ∀ x, x ∈ CongruentPoints1139.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1139.pts cert1139
theorem congruent_rank2zzzzzzzzzzzzzzzzzzr : ∀ x, x ∈ Rank2Cert1130.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1130.rows cert_r2zzzzzzzzzzzzzzzzzzr

theorem cert1140 : CongruentPoints1140.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzs : Rank2Cert1131.rows.all certR2 = true := rfl
theorem congruent1140 : ∀ x, x ∈ CongruentPoints1140.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1140.pts cert1140
theorem congruent_rank2zzzzzzzzzzzzzzzzzzs : ∀ x, x ∈ Rank2Cert1131.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1131.rows cert_r2zzzzzzzzzzzzzzzzzzs

theorem cert1141 : CongruentPoints1141.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzt : Rank2Cert1132.rows.all certR2 = true := rfl
theorem congruent1141 : ∀ x, x ∈ CongruentPoints1141.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1141.pts cert1141
theorem congruent_rank2zzzzzzzzzzzzzzzzzzt : ∀ x, x ∈ Rank2Cert1132.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1132.rows cert_r2zzzzzzzzzzzzzzzzzzt

theorem cert1142 : CongruentPoints1142.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzu : Rank2Cert1133.rows.all certR2 = true := rfl
theorem congruent1142 : ∀ x, x ∈ CongruentPoints1142.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1142.pts cert1142
theorem congruent_rank2zzzzzzzzzzzzzzzzzzu : ∀ x, x ∈ Rank2Cert1133.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1133.rows cert_r2zzzzzzzzzzzzzzzzzzu

theorem cert1143 : CongruentPoints1143.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzv : Rank2Cert1134.rows.all certR2 = true := rfl
theorem congruent1143 : ∀ x, x ∈ CongruentPoints1143.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1143.pts cert1143
theorem congruent_rank2zzzzzzzzzzzzzzzzzzv : ∀ x, x ∈ Rank2Cert1134.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1134.rows cert_r2zzzzzzzzzzzzzzzzzzv

theorem cert1144 : CongruentPoints1144.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzw : Rank2Cert1135.rows.all certR2 = true := rfl
theorem congruent1144 : ∀ x, x ∈ CongruentPoints1144.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1144.pts cert1144
theorem congruent_rank2zzzzzzzzzzzzzzzzzzw : ∀ x, x ∈ Rank2Cert1135.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1135.rows cert_r2zzzzzzzzzzzzzzzzzzw

theorem cert1145 : CongruentPoints1145.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzx : Rank2Cert1136.rows.all certR2 = true := rfl
theorem congruent1145 : ∀ x, x ∈ CongruentPoints1145.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1145.pts cert1145
theorem congruent_rank2zzzzzzzzzzzzzzzzzzx : ∀ x, x ∈ Rank2Cert1136.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1136.rows cert_r2zzzzzzzzzzzzzzzzzzx

theorem cert1146 : CongruentPoints1146.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzy : Rank2Cert1137.rows.all certR2 = true := rfl
theorem congruent1146 : ∀ x, x ∈ CongruentPoints1146.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1146.pts cert1146
theorem congruent_rank2zzzzzzzzzzzzzzzzzzy : ∀ x, x ∈ Rank2Cert1137.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1137.rows cert_r2zzzzzzzzzzzzzzzzzzy

theorem cert1147 : CongruentPoints1147.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzz : Rank2Cert1138.rows.all certR2 = true := rfl
theorem congruent1147 : ∀ x, x ∈ CongruentPoints1147.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1147.pts cert1147
theorem congruent_rank2zzzzzzzzzzzzzzzzzzz : ∀ x, x ∈ Rank2Cert1138.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1138.rows cert_r2zzzzzzzzzzzzzzzzzzz

theorem cert1148 : CongruentPoints1148.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzza : Rank2Cert1139.rows.all certR2 = true := rfl
theorem congruent1148 : ∀ x, x ∈ CongruentPoints1148.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1148.pts cert1148
theorem congruent_rank2zzzzzzzzzzzzzzzzzzza : ∀ x, x ∈ Rank2Cert1139.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1139.rows cert_r2zzzzzzzzzzzzzzzzzzza

theorem cert1149 : CongruentPoints1149.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzb : Rank2Cert1140.rows.all certR2 = true := rfl
theorem congruent1149 : ∀ x, x ∈ CongruentPoints1149.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1149.pts cert1149
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzb : ∀ x, x ∈ Rank2Cert1140.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1140.rows cert_r2zzzzzzzzzzzzzzzzzzzb

theorem cert1150 : CongruentPoints1150.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzc : Rank2Cert1141.rows.all certR2 = true := rfl
theorem congruent1150 : ∀ x, x ∈ CongruentPoints1150.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1150.pts cert1150
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzc : ∀ x, x ∈ Rank2Cert1141.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1141.rows cert_r2zzzzzzzzzzzzzzzzzzzc

theorem cert1151 : CongruentPoints1151.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzd : Rank2Cert1142.rows.all certR2 = true := rfl
theorem congruent1151 : ∀ x, x ∈ CongruentPoints1151.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1151.pts cert1151
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzd : ∀ x, x ∈ Rank2Cert1142.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1142.rows cert_r2zzzzzzzzzzzzzzzzzzzd

theorem cert1152 : CongruentPoints1152.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzze : Rank2Cert1143.rows.all certR2 = true := rfl
theorem congruent1152 : ∀ x, x ∈ CongruentPoints1152.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1152.pts cert1152
theorem congruent_rank2zzzzzzzzzzzzzzzzzzze : ∀ x, x ∈ Rank2Cert1143.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1143.rows cert_r2zzzzzzzzzzzzzzzzzzze

theorem cert1153 : CongruentPoints1153.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzf : Rank2Cert1144.rows.all certR2 = true := rfl
theorem congruent1153 : ∀ x, x ∈ CongruentPoints1153.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1153.pts cert1153
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzf : ∀ x, x ∈ Rank2Cert1144.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1144.rows cert_r2zzzzzzzzzzzzzzzzzzzf

theorem cert1154 : CongruentPoints1154.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzg : Rank2Cert1145.rows.all certR2 = true := rfl
theorem congruent1154 : ∀ x, x ∈ CongruentPoints1154.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1154.pts cert1154
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzg : ∀ x, x ∈ Rank2Cert1145.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1145.rows cert_r2zzzzzzzzzzzzzzzzzzzg

theorem cert1155 : CongruentPoints1155.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzh : Rank2Cert1146.rows.all certR2 = true := rfl
theorem congruent1155 : ∀ x, x ∈ CongruentPoints1155.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1155.pts cert1155
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzh : ∀ x, x ∈ Rank2Cert1146.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1146.rows cert_r2zzzzzzzzzzzzzzzzzzzh

theorem cert1156 : CongruentPoints1156.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzi : Rank2Cert1147.rows.all certR2 = true := rfl
theorem congruent1156 : ∀ x, x ∈ CongruentPoints1156.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1156.pts cert1156
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzi : ∀ x, x ∈ Rank2Cert1147.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1147.rows cert_r2zzzzzzzzzzzzzzzzzzzi

theorem cert1157 : CongruentPoints1157.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzj : Rank2Cert1148.rows.all certR2 = true := rfl
theorem congruent1157 : ∀ x, x ∈ CongruentPoints1157.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1157.pts cert1157
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzj : ∀ x, x ∈ Rank2Cert1148.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1148.rows cert_r2zzzzzzzzzzzzzzzzzzzj

theorem cert1158 : CongruentPoints1158.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzk : Rank2Cert1149.rows.all certR2 = true := rfl
theorem congruent1158 : ∀ x, x ∈ CongruentPoints1158.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1158.pts cert1158
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzk : ∀ x, x ∈ Rank2Cert1149.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1149.rows cert_r2zzzzzzzzzzzzzzzzzzzk

theorem cert1159 : CongruentPoints1159.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzl : Rank2Cert1150.rows.all certR2 = true := rfl
theorem congruent1159 : ∀ x, x ∈ CongruentPoints1159.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1159.pts cert1159
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzl : ∀ x, x ∈ Rank2Cert1150.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1150.rows cert_r2zzzzzzzzzzzzzzzzzzzl

theorem cert1160 : CongruentPoints1160.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzm : Rank2Cert1151.rows.all certR2 = true := rfl
theorem congruent1160 : ∀ x, x ∈ CongruentPoints1160.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1160.pts cert1160
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzm : ∀ x, x ∈ Rank2Cert1151.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1151.rows cert_r2zzzzzzzzzzzzzzzzzzzm

theorem cert1161 : CongruentPoints1161.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzn : Rank2Cert1152.rows.all certR2 = true := rfl
theorem congruent1161 : ∀ x, x ∈ CongruentPoints1161.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1161.pts cert1161
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzn : ∀ x, x ∈ Rank2Cert1152.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1152.rows cert_r2zzzzzzzzzzzzzzzzzzzn

theorem cert1162 : CongruentPoints1162.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzo : Rank2Cert1153.rows.all certR2 = true := rfl
theorem congruent1162 : ∀ x, x ∈ CongruentPoints1162.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1162.pts cert1162
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzo : ∀ x, x ∈ Rank2Cert1153.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1153.rows cert_r2zzzzzzzzzzzzzzzzzzzo

theorem cert1163 : CongruentPoints1163.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzp : Rank2Cert1154.rows.all certR2 = true := rfl
theorem congruent1163 : ∀ x, x ∈ CongruentPoints1163.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1163.pts cert1163
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzp : ∀ x, x ∈ Rank2Cert1154.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1154.rows cert_r2zzzzzzzzzzzzzzzzzzzp

theorem cert1164 : CongruentPoints1164.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzq : Rank2Cert1155.rows.all certR2 = true := rfl
theorem congruent1164 : ∀ x, x ∈ CongruentPoints1164.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1164.pts cert1164
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzq : ∀ x, x ∈ Rank2Cert1155.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1155.rows cert_r2zzzzzzzzzzzzzzzzzzzq

theorem cert1165 : CongruentPoints1165.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzr : Rank2Cert1156.rows.all certR2 = true := rfl
theorem congruent1165 : ∀ x, x ∈ CongruentPoints1165.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1165.pts cert1165
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzr : ∀ x, x ∈ Rank2Cert1156.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1156.rows cert_r2zzzzzzzzzzzzzzzzzzzr

theorem cert1166 : CongruentPoints1166.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzs : Rank2Cert1157.rows.all certR2 = true := rfl
theorem congruent1166 : ∀ x, x ∈ CongruentPoints1166.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1166.pts cert1166
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzs : ∀ x, x ∈ Rank2Cert1157.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1157.rows cert_r2zzzzzzzzzzzzzzzzzzzs

theorem cert1167 : CongruentPoints1167.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzt : Rank2Cert1158.rows.all certR2 = true := rfl
theorem congruent1167 : ∀ x, x ∈ CongruentPoints1167.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1167.pts cert1167
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzt : ∀ x, x ∈ Rank2Cert1158.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1158.rows cert_r2zzzzzzzzzzzzzzzzzzzt

theorem cert1168 : CongruentPoints1168.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzu : Rank2Cert1159.rows.all certR2 = true := rfl
theorem congruent1168 : ∀ x, x ∈ CongruentPoints1168.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1168.pts cert1168
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzu : ∀ x, x ∈ Rank2Cert1159.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1159.rows cert_r2zzzzzzzzzzzzzzzzzzzu

theorem cert1169 : CongruentPoints1169.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzv : Rank2Cert1160.rows.all certR2 = true := rfl
theorem congruent1169 : ∀ x, x ∈ CongruentPoints1169.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1169.pts cert1169
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzv : ∀ x, x ∈ Rank2Cert1160.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1160.rows cert_r2zzzzzzzzzzzzzzzzzzzv

theorem cert1170 : CongruentPoints1170.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzw : Rank2Cert1161.rows.all certR2 = true := rfl
theorem congruent1170 : ∀ x, x ∈ CongruentPoints1170.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1170.pts cert1170
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzw : ∀ x, x ∈ Rank2Cert1161.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1161.rows cert_r2zzzzzzzzzzzzzzzzzzzw

theorem cert1171 : CongruentPoints1171.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzx : Rank2Cert1162.rows.all certR2 = true := rfl
theorem congruent1171 : ∀ x, x ∈ CongruentPoints1171.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1171.pts cert1171
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzx : ∀ x, x ∈ Rank2Cert1162.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1162.rows cert_r2zzzzzzzzzzzzzzzzzzzx

theorem cert1172 : CongruentPoints1172.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzy : Rank2Cert1163.rows.all certR2 = true := rfl
theorem congruent1172 : ∀ x, x ∈ CongruentPoints1172.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1172.pts cert1172
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzy : ∀ x, x ∈ Rank2Cert1163.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1163.rows cert_r2zzzzzzzzzzzzzzzzzzzy

theorem cert1173 : CongruentPoints1173.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzz : Rank2Cert1164.rows.all certR2 = true := rfl
theorem congruent1173 : ∀ x, x ∈ CongruentPoints1173.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1173.pts cert1173
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzz : ∀ x, x ∈ Rank2Cert1164.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1164.rows cert_r2zzzzzzzzzzzzzzzzzzzz

theorem cert1174 : CongruentPoints1174.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzza : Rank2Cert1165.rows.all certR2 = true := rfl
theorem congruent1174 : ∀ x, x ∈ CongruentPoints1174.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1174.pts cert1174
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzza : ∀ x, x ∈ Rank2Cert1165.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1165.rows cert_r2zzzzzzzzzzzzzzzzzzzza

theorem cert1175 : CongruentPoints1175.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzb : Rank2Cert1166.rows.all certR2 = true := rfl
theorem congruent1175 : ∀ x, x ∈ CongruentPoints1175.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1175.pts cert1175
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzb : ∀ x, x ∈ Rank2Cert1166.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1166.rows cert_r2zzzzzzzzzzzzzzzzzzzzb

theorem cert1176 : CongruentPoints1176.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzc : Rank2Cert1167.rows.all certR2 = true := rfl
theorem congruent1176 : ∀ x, x ∈ CongruentPoints1176.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1176.pts cert1176
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzc : ∀ x, x ∈ Rank2Cert1167.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1167.rows cert_r2zzzzzzzzzzzzzzzzzzzzc

theorem cert1177 : CongruentPoints1177.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzd : Rank2Cert1168.rows.all certR2 = true := rfl
theorem congruent1177 : ∀ x, x ∈ CongruentPoints1177.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1177.pts cert1177
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzd : ∀ x, x ∈ Rank2Cert1168.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1168.rows cert_r2zzzzzzzzzzzzzzzzzzzzd

theorem cert1178 : CongruentPoints1178.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzze : Rank2Cert1169.rows.all certR2 = true := rfl
theorem congruent1178 : ∀ x, x ∈ CongruentPoints1178.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1178.pts cert1178
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzze : ∀ x, x ∈ Rank2Cert1169.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1169.rows cert_r2zzzzzzzzzzzzzzzzzzzze

theorem cert1179 : CongruentPoints1179.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzf : Rank2Cert1170.rows.all certR2 = true := rfl
theorem congruent1179 : ∀ x, x ∈ CongruentPoints1179.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1179.pts cert1179
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzf : ∀ x, x ∈ Rank2Cert1170.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1170.rows cert_r2zzzzzzzzzzzzzzzzzzzzf

theorem cert1180 : CongruentPoints1180.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzg : Rank2Cert1171.rows.all certR2 = true := rfl
theorem congruent1180 : ∀ x, x ∈ CongruentPoints1180.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1180.pts cert1180
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzg : ∀ x, x ∈ Rank2Cert1171.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1171.rows cert_r2zzzzzzzzzzzzzzzzzzzzg

theorem cert1181 : CongruentPoints1181.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzh : Rank2Cert1172.rows.all certR2 = true := rfl
theorem congruent1181 : ∀ x, x ∈ CongruentPoints1181.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1181.pts cert1181
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzh : ∀ x, x ∈ Rank2Cert1172.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1172.rows cert_r2zzzzzzzzzzzzzzzzzzzzh

theorem cert1182 : CongruentPoints1182.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzi : Rank2Cert1173.rows.all certR2 = true := rfl
theorem congruent1182 : ∀ x, x ∈ CongruentPoints1182.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1182.pts cert1182
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzi : ∀ x, x ∈ Rank2Cert1173.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1173.rows cert_r2zzzzzzzzzzzzzzzzzzzzi

theorem cert1183 : CongruentPoints1183.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzj : Rank2Cert1174.rows.all certR2 = true := rfl
theorem congruent1183 : ∀ x, x ∈ CongruentPoints1183.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1183.pts cert1183
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzj : ∀ x, x ∈ Rank2Cert1174.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1174.rows cert_r2zzzzzzzzzzzzzzzzzzzzj

theorem cert1184 : CongruentPoints1184.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzk : Rank2Cert1175.rows.all certR2 = true := rfl
theorem congruent1184 : ∀ x, x ∈ CongruentPoints1184.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1184.pts cert1184
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzk : ∀ x, x ∈ Rank2Cert1175.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1175.rows cert_r2zzzzzzzzzzzzzzzzzzzzk

theorem cert1185 : CongruentPoints1185.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzl : Rank2Cert1176.rows.all certR2 = true := rfl
theorem congruent1185 : ∀ x, x ∈ CongruentPoints1185.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1185.pts cert1185
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzl : ∀ x, x ∈ Rank2Cert1176.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1176.rows cert_r2zzzzzzzzzzzzzzzzzzzzl

theorem cert1186 : CongruentPoints1186.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzm : Rank2Cert1177.rows.all certR2 = true := rfl
theorem congruent1186 : ∀ x, x ∈ CongruentPoints1186.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1186.pts cert1186
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzm : ∀ x, x ∈ Rank2Cert1177.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1177.rows cert_r2zzzzzzzzzzzzzzzzzzzzm

theorem cert1187 : CongruentPoints1187.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzn : Rank2Cert1178.rows.all certR2 = true := rfl
theorem congruent1187 : ∀ x, x ∈ CongruentPoints1187.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1187.pts cert1187
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzn : ∀ x, x ∈ Rank2Cert1178.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1178.rows cert_r2zzzzzzzzzzzzzzzzzzzzn

theorem cert1188 : CongruentPoints1188.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzo : Rank2Cert1179.rows.all certR2 = true := rfl
theorem congruent1188 : ∀ x, x ∈ CongruentPoints1188.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1188.pts cert1188
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzo : ∀ x, x ∈ Rank2Cert1179.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1179.rows cert_r2zzzzzzzzzzzzzzzzzzzzo

theorem cert1189 : CongruentPoints1189.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzp : Rank2Cert1180.rows.all certR2 = true := rfl
theorem congruent1189 : ∀ x, x ∈ CongruentPoints1189.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1189.pts cert1189
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzp : ∀ x, x ∈ Rank2Cert1180.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1180.rows cert_r2zzzzzzzzzzzzzzzzzzzzp

theorem cert1190 : CongruentPoints1190.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzq : Rank2Cert1181.rows.all certR2 = true := rfl
theorem congruent1190 : ∀ x, x ∈ CongruentPoints1190.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1190.pts cert1190
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzq : ∀ x, x ∈ Rank2Cert1181.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1181.rows cert_r2zzzzzzzzzzzzzzzzzzzzq

theorem cert1191 : CongruentPoints1191.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzr : Rank2Cert1182.rows.all certR2 = true := rfl
theorem congruent1191 : ∀ x, x ∈ CongruentPoints1191.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1191.pts cert1191
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzr : ∀ x, x ∈ Rank2Cert1182.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1182.rows cert_r2zzzzzzzzzzzzzzzzzzzzr

theorem cert1192 : CongruentPoints1192.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzs : Rank2Cert1183.rows.all certR2 = true := rfl
theorem congruent1192 : ∀ x, x ∈ CongruentPoints1192.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1192.pts cert1192
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzs : ∀ x, x ∈ Rank2Cert1183.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1183.rows cert_r2zzzzzzzzzzzzzzzzzzzzs

theorem cert1193 : CongruentPoints1193.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzt : Rank2Cert1184.rows.all certR2 = true := rfl
theorem congruent1193 : ∀ x, x ∈ CongruentPoints1193.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1193.pts cert1193
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzt : ∀ x, x ∈ Rank2Cert1184.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1184.rows cert_r2zzzzzzzzzzzzzzzzzzzzt

theorem cert1194 : CongruentPoints1194.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzu : Rank2Cert1185.rows.all certR2 = true := rfl
theorem congruent1194 : ∀ x, x ∈ CongruentPoints1194.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1194.pts cert1194
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzu : ∀ x, x ∈ Rank2Cert1185.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1185.rows cert_r2zzzzzzzzzzzzzzzzzzzzu

theorem cert1195 : CongruentPoints1195.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzv : Rank2Cert1186.rows.all certR2 = true := rfl
theorem congruent1195 : ∀ x, x ∈ CongruentPoints1195.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1195.pts cert1195
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzv : ∀ x, x ∈ Rank2Cert1186.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1186.rows cert_r2zzzzzzzzzzzzzzzzzzzzv

theorem cert1196 : CongruentPoints1196.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzw : Rank2Cert1187.rows.all certR2 = true := rfl
theorem congruent1196 : ∀ x, x ∈ CongruentPoints1196.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1196.pts cert1196
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzw : ∀ x, x ∈ Rank2Cert1187.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1187.rows cert_r2zzzzzzzzzzzzzzzzzzzzw

theorem cert1197 : CongruentPoints1197.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzx : Rank2Cert1188.rows.all certR2 = true := rfl
theorem congruent1197 : ∀ x, x ∈ CongruentPoints1197.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1197.pts cert1197
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzx : ∀ x, x ∈ Rank2Cert1188.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1188.rows cert_r2zzzzzzzzzzzzzzzzzzzzx

theorem cert1198 : CongruentPoints1198.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzy : Rank2Cert1189.rows.all certR2 = true := rfl
theorem congruent1198 : ∀ x, x ∈ CongruentPoints1198.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1198.pts cert1198
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzy : ∀ x, x ∈ Rank2Cert1189.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1189.rows cert_r2zzzzzzzzzzzzzzzzzzzzy

theorem cert1199 : CongruentPoints1199.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzz : Rank2Cert1190.rows.all certR2 = true := rfl
theorem congruent1199 : ∀ x, x ∈ CongruentPoints1199.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1199.pts cert1199
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzz : ∀ x, x ∈ Rank2Cert1190.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1190.rows cert_r2zzzzzzzzzzzzzzzzzzzzz

theorem cert1200 : CongruentPoints1200.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzza : Rank2Cert1191.rows.all certR2 = true := rfl
theorem congruent1200 : ∀ x, x ∈ CongruentPoints1200.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1200.pts cert1200
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzza : ∀ x, x ∈ Rank2Cert1191.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1191.rows cert_r2zzzzzzzzzzzzzzzzzzzzza

theorem cert1201 : CongruentPoints1201.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzzb : Rank2Cert1192.rows.all certR2 = true := rfl
theorem congruent1201 : ∀ x, x ∈ CongruentPoints1201.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1201.pts cert1201
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzzb : ∀ x, x ∈ Rank2Cert1192.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1192.rows cert_r2zzzzzzzzzzzzzzzzzzzzzb

theorem cert1202 : CongruentPoints1202.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzzc : Rank2Cert1193.rows.all certR2 = true := rfl
theorem congruent1202 : ∀ x, x ∈ CongruentPoints1202.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1202.pts cert1202
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzzc : ∀ x, x ∈ Rank2Cert1193.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1193.rows cert_r2zzzzzzzzzzzzzzzzzzzzzc

theorem cert1203 : CongruentPoints1203.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzzd : Rank2Cert1194.rows.all certR2 = true := rfl
theorem congruent1203 : ∀ x, x ∈ CongruentPoints1203.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1203.pts cert1203
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzzd : ∀ x, x ∈ Rank2Cert1194.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1194.rows cert_r2zzzzzzzzzzzzzzzzzzzzzd

theorem cert1204 : CongruentPoints1204.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzze : Rank2Cert1195.rows.all certR2 = true := rfl
theorem congruent1204 : ∀ x, x ∈ CongruentPoints1204.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1204.pts cert1204
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzze : ∀ x, x ∈ Rank2Cert1195.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1195.rows cert_r2zzzzzzzzzzzzzzzzzzzzze

theorem cert1205 : CongruentPoints1205.pts.all certRow = true := rfl
theorem cert_r2zzzzzzzzzzzzzzzzzzzzzf : Rank2Cert1196.rows.all certR2 = true := rfl
theorem congruent1205 : ∀ x, x ∈ CongruentPoints1205.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints1205.pts cert1205
theorem congruent_rank2zzzzzzzzzzzzzzzzzzzzzf : ∀ x, x ∈ Rank2Cert1196.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert1196.rows cert_r2zzzzzzzzzzzzzzzzzzzzzf

end CongruentTriangle2

#print axioms CongruentTriangle2.congruent807
#print axioms CongruentTriangle2.congruent_rank2zzzzzr
#print axioms CongruentTriangle2.congruent808
#print axioms CongruentTriangle2.congruent_rank2zzzzzs
#print axioms CongruentTriangle2.congruent809
#print axioms CongruentTriangle2.congruent_rank2zzzzzt
#print axioms CongruentTriangle2.congruent810
#print axioms CongruentTriangle2.congruent_rank2zzzzzu
#print axioms CongruentTriangle2.congruent811
#print axioms CongruentTriangle2.congruent_rank2zzzzzv
#print axioms CongruentTriangle2.congruent812
#print axioms CongruentTriangle2.congruent_rank2zzzzzw
#print axioms CongruentTriangle2.congruent813
#print axioms CongruentTriangle2.congruent_rank2zzzzzx
#print axioms CongruentTriangle2.congruent806
#print axioms CongruentTriangle2.congruent_rank2zzzzzq
#print axioms CongruentTriangle2.congruent814
#print axioms CongruentTriangle2.congruent_rank2zzzzzy
#print axioms CongruentTriangle2.congruent815
#print axioms CongruentTriangle2.congruent_rank2zzzzzz
#print axioms CongruentTriangle2.congruent816
#print axioms CongruentTriangle2.congruent_rank2zzzzzza
#print axioms CongruentTriangle2.congruent817
#print axioms CongruentTriangle2.congruent_rank2zzzzzzb
#print axioms CongruentTriangle2.congruent818
#print axioms CongruentTriangle2.congruent_rank2zzzzzzc
#print axioms CongruentTriangle2.congruent819
#print axioms CongruentTriangle2.congruent_rank2zzzzzzd
#print axioms CongruentTriangle2.congruent820
#print axioms CongruentTriangle2.congruent_rank2zzzzzze
#print axioms CongruentTriangle2.congruent821
#print axioms CongruentTriangle2.congruent_rank2zzzzzzf
#print axioms CongruentTriangle2.congruent822
#print axioms CongruentTriangle2.congruent_rank2zzzzzzg
#print axioms CongruentTriangle2.congruent823
#print axioms CongruentTriangle2.congruent_rank2zzzzzzh
#print axioms CongruentTriangle2.congruent824
#print axioms CongruentTriangle2.congruent_rank2zzzzzzi
#print axioms CongruentTriangle2.congruent825
#print axioms CongruentTriangle2.congruent_rank2zzzzzzj
#print axioms CongruentTriangle2.congruent826
#print axioms CongruentTriangle2.congruent_rank2zzzzzzk
#print axioms CongruentTriangle2.congruent827
#print axioms CongruentTriangle2.congruent_rank2zzzzzzl
#print axioms CongruentTriangle2.congruent828
#print axioms CongruentTriangle2.congruent_rank2zzzzzzm
#print axioms CongruentTriangle2.congruent829
#print axioms CongruentTriangle2.congruent_rank2zzzzzzn
#print axioms CongruentTriangle2.congruent830
#print axioms CongruentTriangle2.congruent_rank2zzzzzzo
#print axioms CongruentTriangle2.congruent831
#print axioms CongruentTriangle2.congruent_rank2zzzzzzp
#print axioms CongruentTriangle2.congruent832
#print axioms CongruentTriangle2.congruent_rank2zzzzzzq
#print axioms CongruentTriangle2.congruent833
#print axioms CongruentTriangle2.congruent_rank2zzzzzzr
#print axioms CongruentTriangle2.congruent834
#print axioms CongruentTriangle2.congruent_rank2zzzzzzs
#print axioms CongruentTriangle2.congruent835
#print axioms CongruentTriangle2.congruent_rank2zzzzzzt
#print axioms CongruentTriangle2.congruent836
#print axioms CongruentTriangle2.congruent_rank2zzzzzzu
#print axioms CongruentTriangle2.congruent837
#print axioms CongruentTriangle2.congruent_rank2zzzzzzv
#print axioms CongruentTriangle2.congruent838
#print axioms CongruentTriangle2.congruent_rank2zzzzzzw
#print axioms CongruentTriangle2.congruent839
#print axioms CongruentTriangle2.congruent_rank2zzzzzzx
#print axioms CongruentTriangle2.congruent840
#print axioms CongruentTriangle2.congruent_rank2zzzzzzy
#print axioms CongruentTriangle2.congruent841
#print axioms CongruentTriangle2.congruent_rank2zzzzzzz
#print axioms CongruentTriangle2.congruent842
#print axioms CongruentTriangle2.congruent_rank2zzzzzzza
#print axioms CongruentTriangle2.congruent843
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzb
#print axioms CongruentTriangle2.congruent844
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzc
#print axioms CongruentTriangle2.congruent845
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzd
#print axioms CongruentTriangle2.congruent846
#print axioms CongruentTriangle2.congruent_rank2zzzzzzze
#print axioms CongruentTriangle2.congruent847
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzf
#print axioms CongruentTriangle2.congruent848
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzg
#print axioms CongruentTriangle2.congruent849
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzh
#print axioms CongruentTriangle2.congruent850
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzi
#print axioms CongruentTriangle2.congruent851
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzj
#print axioms CongruentTriangle2.congruent852
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzk
#print axioms CongruentTriangle2.congruent853
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzl
#print axioms CongruentTriangle2.congruent854
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzm
#print axioms CongruentTriangle2.congruent855
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzn
#print axioms CongruentTriangle2.congruent856
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzo
#print axioms CongruentTriangle2.congruent857
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzp
#print axioms CongruentTriangle2.congruent858
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzq
#print axioms CongruentTriangle2.congruent859
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzr
#print axioms CongruentTriangle2.congruent860
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzs
#print axioms CongruentTriangle2.congruent861
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzt
#print axioms CongruentTriangle2.congruent862
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzu
#print axioms CongruentTriangle2.congruent863
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzv
#print axioms CongruentTriangle2.congruent864
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzw
#print axioms CongruentTriangle2.congruent865
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzx
#print axioms CongruentTriangle2.congruent866
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzy
#print axioms CongruentTriangle2.congruent867
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzz
#print axioms CongruentTriangle2.congruent868
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzza
#print axioms CongruentTriangle2.congruent869
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzb
#print axioms CongruentTriangle2.congruent870
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzc
#print axioms CongruentTriangle2.congruent871
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzd
#print axioms CongruentTriangle2.congruent872
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzze
#print axioms CongruentTriangle2.congruent873
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzf
#print axioms CongruentTriangle2.congruent874
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzg
#print axioms CongruentTriangle2.congruent875
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzh
#print axioms CongruentTriangle2.congruent876
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzi
#print axioms CongruentTriangle2.congruent877
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzj
#print axioms CongruentTriangle2.congruent878
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzk
#print axioms CongruentTriangle2.congruent879
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzl
#print axioms CongruentTriangle2.congruent880
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzm
#print axioms CongruentTriangle2.congruent881
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzn
#print axioms CongruentTriangle2.congruent882
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzo
#print axioms CongruentTriangle2.congruent883
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzp
#print axioms CongruentTriangle2.congruent884
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzq
#print axioms CongruentTriangle2.congruent885
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzr
#print axioms CongruentTriangle2.congruent886
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzs
#print axioms CongruentTriangle2.congruent887
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzt
#print axioms CongruentTriangle2.congruent888
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzu
#print axioms CongruentTriangle2.congruent889
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzv
#print axioms CongruentTriangle2.congruent890
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzw
#print axioms CongruentTriangle2.congruent891
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzx
#print axioms CongruentTriangle2.congruent892
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzy
#print axioms CongruentTriangle2.congruent893
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzz
#print axioms CongruentTriangle2.congruent894
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzza
#print axioms CongruentTriangle2.congruent895
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzb
#print axioms CongruentTriangle2.congruent896
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzc
#print axioms CongruentTriangle2.congruent897
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzd
#print axioms CongruentTriangle2.congruent898
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzze
#print axioms CongruentTriangle2.congruent899
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzf
#print axioms CongruentTriangle2.congruent900
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzg
#print axioms CongruentTriangle2.congruent901
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzh
#print axioms CongruentTriangle2.congruent902
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzi
#print axioms CongruentTriangle2.congruent903
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzj
#print axioms CongruentTriangle2.congruent904
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzk
#print axioms CongruentTriangle2.congruent905
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzl
#print axioms CongruentTriangle2.congruent906
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzm
#print axioms CongruentTriangle2.congruent907
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzn
#print axioms CongruentTriangle2.congruent908
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzo
#print axioms CongruentTriangle2.congruent909
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzp
#print axioms CongruentTriangle2.congruent910
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzq
#print axioms CongruentTriangle2.congruent911
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzr
#print axioms CongruentTriangle2.congruent912
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzs
#print axioms CongruentTriangle2.congruent913
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzt
#print axioms CongruentTriangle2.congruent914
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzu
#print axioms CongruentTriangle2.congruent915
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzv
#print axioms CongruentTriangle2.congruent916
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzw
#print axioms CongruentTriangle2.congruent917
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzx
#print axioms CongruentTriangle2.congruent918
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzy
#print axioms CongruentTriangle2.congruent919
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzz
#print axioms CongruentTriangle2.congruent920
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzza
#print axioms CongruentTriangle2.congruent921
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzb
#print axioms CongruentTriangle2.congruent922
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzc
#print axioms CongruentTriangle2.congruent923
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzd
#print axioms CongruentTriangle2.congruent924
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzze
#print axioms CongruentTriangle2.congruent925
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzf
#print axioms CongruentTriangle2.congruent926
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzg
#print axioms CongruentTriangle2.congruent927
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzh
#print axioms CongruentTriangle2.congruent928
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzi
#print axioms CongruentTriangle2.congruent929
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzj
#print axioms CongruentTriangle2.congruent930
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzk
#print axioms CongruentTriangle2.congruent931
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzl
#print axioms CongruentTriangle2.congruent932
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzm
#print axioms CongruentTriangle2.congruent933
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzn
#print axioms CongruentTriangle2.congruent934
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzo
#print axioms CongruentTriangle2.congruent935
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzp
#print axioms CongruentTriangle2.congruent936
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzq
#print axioms CongruentTriangle2.congruent937
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzr
#print axioms CongruentTriangle2.congruent938
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzs
#print axioms CongruentTriangle2.congruent939
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzt
#print axioms CongruentTriangle2.congruent940
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzu
#print axioms CongruentTriangle2.congruent941
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzv
#print axioms CongruentTriangle2.congruent942
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzw
#print axioms CongruentTriangle2.congruent943
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzx
#print axioms CongruentTriangle2.congruent944
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzy
#print axioms CongruentTriangle2.congruent945
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzz
#print axioms CongruentTriangle2.congruent946
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzza
#print axioms CongruentTriangle2.congruent947
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzb
#print axioms CongruentTriangle2.congruent948
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzc
#print axioms CongruentTriangle2.congruent949
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzd
#print axioms CongruentTriangle2.congruent950
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzze
#print axioms CongruentTriangle2.congruent951
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzf
#print axioms CongruentTriangle2.congruent952
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzg
#print axioms CongruentTriangle2.congruent953
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzh
#print axioms CongruentTriangle2.congruent954
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzi
#print axioms CongruentTriangle2.congruent955
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzj
#print axioms CongruentTriangle2.congruent956
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzk
#print axioms CongruentTriangle2.congruent957
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzl
#print axioms CongruentTriangle2.congruent958
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzm
#print axioms CongruentTriangle2.congruent959
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzn
#print axioms CongruentTriangle2.congruent960
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzo
#print axioms CongruentTriangle2.congruent961
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzp
#print axioms CongruentTriangle2.congruent962
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzq
#print axioms CongruentTriangle2.congruent963
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzr
#print axioms CongruentTriangle2.congruent964
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzs
#print axioms CongruentTriangle2.congruent965
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzt
#print axioms CongruentTriangle2.congruent966
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzu
#print axioms CongruentTriangle2.congruent967
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzv
#print axioms CongruentTriangle2.congruent968
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzw
#print axioms CongruentTriangle2.congruent969
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzx
#print axioms CongruentTriangle2.congruent970
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzy
#print axioms CongruentTriangle2.congruent971
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzz
#print axioms CongruentTriangle2.congruent972
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzza
#print axioms CongruentTriangle2.congruent973
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzb
#print axioms CongruentTriangle2.congruent974
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzc
#print axioms CongruentTriangle2.congruent975
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzd
#print axioms CongruentTriangle2.congruent976
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzze
#print axioms CongruentTriangle2.congruent977
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzf
#print axioms CongruentTriangle2.congruent978
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzg
#print axioms CongruentTriangle2.congruent979
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzh
#print axioms CongruentTriangle2.congruent980
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzi
#print axioms CongruentTriangle2.congruent981
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzj
#print axioms CongruentTriangle2.congruent982
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzk
#print axioms CongruentTriangle2.congruent983
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzl
#print axioms CongruentTriangle2.congruent984
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzm
#print axioms CongruentTriangle2.congruent985
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzn
#print axioms CongruentTriangle2.congruent986
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzo
#print axioms CongruentTriangle2.congruent987
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzp
#print axioms CongruentTriangle2.congruent988
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzq
#print axioms CongruentTriangle2.congruent989
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzr
#print axioms CongruentTriangle2.congruent990
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzs
#print axioms CongruentTriangle2.congruent991
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzt
#print axioms CongruentTriangle2.congruent992
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzu
#print axioms CongruentTriangle2.congruent993
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzv
#print axioms CongruentTriangle2.congruent994
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzw
#print axioms CongruentTriangle2.congruent995
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzx
#print axioms CongruentTriangle2.congruent996
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzy
#print axioms CongruentTriangle2.congruent997
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzz
#print axioms CongruentTriangle2.congruent998
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzza
#print axioms CongruentTriangle2.congruent999
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzb
#print axioms CongruentTriangle2.congruent1000
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzc
#print axioms CongruentTriangle2.congruent1001
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzd
#print axioms CongruentTriangle2.congruent1002
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzze
#print axioms CongruentTriangle2.congruent1003
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzf
#print axioms CongruentTriangle2.congruent1004
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzg
#print axioms CongruentTriangle2.congruent1005
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzh
#print axioms CongruentTriangle2.congruent1006
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzi
#print axioms CongruentTriangle2.congruent1007
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzj
#print axioms CongruentTriangle2.congruent1008
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzk
#print axioms CongruentTriangle2.congruent1009
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzl
#print axioms CongruentTriangle2.congruent1010
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzm
#print axioms CongruentTriangle2.congruent1011
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzn
#print axioms CongruentTriangle2.congruent1012
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzo
#print axioms CongruentTriangle2.congruent1013
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzp
#print axioms CongruentTriangle2.congruent1014
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzq
#print axioms CongruentTriangle2.congruent1015
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzr
#print axioms CongruentTriangle2.congruent1016
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzs
#print axioms CongruentTriangle2.congruent1017
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzt
#print axioms CongruentTriangle2.congruent1018
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzu
#print axioms CongruentTriangle2.congruent1019
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzv
#print axioms CongruentTriangle2.congruent1020
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzw
#print axioms CongruentTriangle2.congruent1021
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzx
#print axioms CongruentTriangle2.congruent1022
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzy
#print axioms CongruentTriangle2.congruent1023
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzz
#print axioms CongruentTriangle2.congruent1024
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzza
#print axioms CongruentTriangle2.congruent1025
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzb
#print axioms CongruentTriangle2.congruent1026
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzc
#print axioms CongruentTriangle2.congruent1027
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzd
#print axioms CongruentTriangle2.congruent1028
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzze
#print axioms CongruentTriangle2.congruent1029
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzf
#print axioms CongruentTriangle2.congruent1030
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzg
#print axioms CongruentTriangle2.congruent1031
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzh
#print axioms CongruentTriangle2.congruent1032
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzi
#print axioms CongruentTriangle2.congruent1033
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzj
#print axioms CongruentTriangle2.congruent1034
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzk
#print axioms CongruentTriangle2.congruent1035
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzl
#print axioms CongruentTriangle2.congruent1036
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzm
#print axioms CongruentTriangle2.congruent1037
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzn
#print axioms CongruentTriangle2.congruent1038
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzo
#print axioms CongruentTriangle2.congruent1039
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzp
#print axioms CongruentTriangle2.congruent1040
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzq
#print axioms CongruentTriangle2.congruent1041
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzr
#print axioms CongruentTriangle2.congruent1042
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzs
#print axioms CongruentTriangle2.congruent1043
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzt
#print axioms CongruentTriangle2.congruent1044
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzu
#print axioms CongruentTriangle2.congruent1045
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzv
#print axioms CongruentTriangle2.congruent1046
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzw
#print axioms CongruentTriangle2.congruent1047
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzx
#print axioms CongruentTriangle2.congruent1048
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzy
#print axioms CongruentTriangle2.congruent1049
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzz
#print axioms CongruentTriangle2.congruent1050
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzza
#print axioms CongruentTriangle2.congruent1051
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzb
#print axioms CongruentTriangle2.congruent1052
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzc
#print axioms CongruentTriangle2.congruent1053
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzd
#print axioms CongruentTriangle2.congruent1054
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzze
#print axioms CongruentTriangle2.congruent1055
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzf
#print axioms CongruentTriangle2.congruent1056
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzg
#print axioms CongruentTriangle2.congruent1057
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzh
#print axioms CongruentTriangle2.congruent1058
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzi
#print axioms CongruentTriangle2.congruent1059
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzj
#print axioms CongruentTriangle2.congruent1060
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzk
#print axioms CongruentTriangle2.congruent1061
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzl
#print axioms CongruentTriangle2.congruent1062
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzm
#print axioms CongruentTriangle2.congruent1063
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzn
#print axioms CongruentTriangle2.congruent1064
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzo
#print axioms CongruentTriangle2.congruent1065
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzp
#print axioms CongruentTriangle2.congruent1066
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzq
#print axioms CongruentTriangle2.congruent1067
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzr
#print axioms CongruentTriangle2.congruent1068
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzs
#print axioms CongruentTriangle2.congruent1069
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzt
#print axioms CongruentTriangle2.congruent1070
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzu
#print axioms CongruentTriangle2.congruent1071
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzv
#print axioms CongruentTriangle2.congruent1072
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzw
#print axioms CongruentTriangle2.congruent1073
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzx
#print axioms CongruentTriangle2.congruent1074
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzy
#print axioms CongruentTriangle2.congruent1075
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzz
#print axioms CongruentTriangle2.congruent1076
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzza
#print axioms CongruentTriangle2.congruent1077
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzb
#print axioms CongruentTriangle2.congruent1078
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzc
#print axioms CongruentTriangle2.congruent1079
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzd
#print axioms CongruentTriangle2.congruent1080
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzze
#print axioms CongruentTriangle2.congruent1081
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzf
#print axioms CongruentTriangle2.congruent1082
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzg
#print axioms CongruentTriangle2.congruent1083
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzh
#print axioms CongruentTriangle2.congruent1084
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzi
#print axioms CongruentTriangle2.congruent1085
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzj
#print axioms CongruentTriangle2.congruent1086
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzk
#print axioms CongruentTriangle2.congruent1087
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzl
#print axioms CongruentTriangle2.congruent1088
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzm
#print axioms CongruentTriangle2.congruent1089
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzn
#print axioms CongruentTriangle2.congruent1090
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzo
#print axioms CongruentTriangle2.congruent1091
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzp
#print axioms CongruentTriangle2.congruent1092
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzq
#print axioms CongruentTriangle2.congruent1093
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzr
#print axioms CongruentTriangle2.congruent1094
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzs
#print axioms CongruentTriangle2.congruent1095
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzt
#print axioms CongruentTriangle2.congruent1096
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzza
#print axioms CongruentTriangle2.congruent1097
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzb
#print axioms CongruentTriangle2.congruent1098
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzc
#print axioms CongruentTriangle2.congruent1099
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzd
#print axioms CongruentTriangle2.congruent1100
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzze
#print axioms CongruentTriangle2.congruent1101
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzf
#print axioms CongruentTriangle2.congruent1102
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzg
#print axioms CongruentTriangle2.congruent1103
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzh
#print axioms CongruentTriangle2.congruent1104
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzi
#print axioms CongruentTriangle2.congruent1105
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzj
#print axioms CongruentTriangle2.congruent1106
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzk
#print axioms CongruentTriangle2.congruent1107
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzl
#print axioms CongruentTriangle2.congruent1108
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzm
#print axioms CongruentTriangle2.congruent1109
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzn
#print axioms CongruentTriangle2.congruent1110
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzo
#print axioms CongruentTriangle2.congruent1111
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzp
#print axioms CongruentTriangle2.congruent1112
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzq
#print axioms CongruentTriangle2.congruent1113
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzr
#print axioms CongruentTriangle2.congruent1114
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzs
#print axioms CongruentTriangle2.congruent1115
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzt
#print axioms CongruentTriangle2.congruent1116
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzu
#print axioms CongruentTriangle2.congruent1117
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzv
#print axioms CongruentTriangle2.congruent1118
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzw
#print axioms CongruentTriangle2.congruent1119
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzx
#print axioms CongruentTriangle2.congruent1120
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzy
#print axioms CongruentTriangle2.congruent1121
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzz
#print axioms CongruentTriangle2.congruent1122
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzza
#print axioms CongruentTriangle2.congruent1123
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzb
#print axioms CongruentTriangle2.congruent1124
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzc
#print axioms CongruentTriangle2.congruent1125
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzd
#print axioms CongruentTriangle2.congruent1126
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzze
#print axioms CongruentTriangle2.congruent1127
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzf
#print axioms CongruentTriangle2.congruent1128
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzg
#print axioms CongruentTriangle2.congruent1129
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzh
#print axioms CongruentTriangle2.congruent1130
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzi
#print axioms CongruentTriangle2.congruent1131
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzj
#print axioms CongruentTriangle2.congruent1132
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzk
#print axioms CongruentTriangle2.congruent1133
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzl
#print axioms CongruentTriangle2.congruent1134
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzm
#print axioms CongruentTriangle2.congruent1135
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzn
#print axioms CongruentTriangle2.congruent1136
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzo
#print axioms CongruentTriangle2.congruent1137
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzp
#print axioms CongruentTriangle2.congruent1138
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzq
#print axioms CongruentTriangle2.congruent1139
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzr
#print axioms CongruentTriangle2.congruent1140
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzs
#print axioms CongruentTriangle2.congruent1141
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzt
#print axioms CongruentTriangle2.congruent1142
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzu
#print axioms CongruentTriangle2.congruent1143
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzv
#print axioms CongruentTriangle2.congruent1144
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzw
#print axioms CongruentTriangle2.congruent1145
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzx
#print axioms CongruentTriangle2.congruent1146
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzy
#print axioms CongruentTriangle2.congruent1147
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzz
#print axioms CongruentTriangle2.congruent1148
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzza
#print axioms CongruentTriangle2.congruent1149
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzb
#print axioms CongruentTriangle2.congruent1150
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzc
#print axioms CongruentTriangle2.congruent1151
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzd
#print axioms CongruentTriangle2.congruent1152
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzze
#print axioms CongruentTriangle2.congruent1153
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzf
#print axioms CongruentTriangle2.congruent1154
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzg
#print axioms CongruentTriangle2.congruent1155
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzh
#print axioms CongruentTriangle2.congruent1156
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzi
#print axioms CongruentTriangle2.congruent1157
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzj
#print axioms CongruentTriangle2.congruent1158
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzk
#print axioms CongruentTriangle2.congruent1159
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzl
#print axioms CongruentTriangle2.congruent1160
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzm
#print axioms CongruentTriangle2.congruent1161
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzn
#print axioms CongruentTriangle2.congruent1162
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzo
#print axioms CongruentTriangle2.congruent1163
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzp
#print axioms CongruentTriangle2.congruent1164
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzq
#print axioms CongruentTriangle2.congruent1165
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzr
#print axioms CongruentTriangle2.congruent1166
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzs
#print axioms CongruentTriangle2.congruent1167
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzt
#print axioms CongruentTriangle2.congruent1168
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzu
#print axioms CongruentTriangle2.congruent1169
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzv
#print axioms CongruentTriangle2.congruent1170
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzw
#print axioms CongruentTriangle2.congruent1171
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzx
#print axioms CongruentTriangle2.congruent1172
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzy
#print axioms CongruentTriangle2.congruent1173
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzz
#print axioms CongruentTriangle2.congruent1174
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzza
#print axioms CongruentTriangle2.congruent1175
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzb
#print axioms CongruentTriangle2.congruent1176
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzc
#print axioms CongruentTriangle2.congruent1177
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzd
#print axioms CongruentTriangle2.congruent1178
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzze
#print axioms CongruentTriangle2.congruent1179
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzf
#print axioms CongruentTriangle2.congruent1180
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzg
#print axioms CongruentTriangle2.congruent1181
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzh
#print axioms CongruentTriangle2.congruent1182
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzi
#print axioms CongruentTriangle2.congruent1183
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzj
#print axioms CongruentTriangle2.congruent1184
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzk
#print axioms CongruentTriangle2.congruent1185
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzl
#print axioms CongruentTriangle2.congruent1186
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzm
#print axioms CongruentTriangle2.congruent1187
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzn
#print axioms CongruentTriangle2.congruent1188
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzo
#print axioms CongruentTriangle2.congruent1189
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzp
#print axioms CongruentTriangle2.congruent1190
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzq
#print axioms CongruentTriangle2.congruent1191
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzr
#print axioms CongruentTriangle2.congruent1192
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzs
#print axioms CongruentTriangle2.congruent1193
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzt
#print axioms CongruentTriangle2.congruent1194
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzu
#print axioms CongruentTriangle2.congruent1195
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzv
#print axioms CongruentTriangle2.congruent1196
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzw
#print axioms CongruentTriangle2.congruent1197
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzx
#print axioms CongruentTriangle2.congruent1198
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzy
#print axioms CongruentTriangle2.congruent1199
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzz
#print axioms CongruentTriangle2.congruent1200
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzza
#print axioms CongruentTriangle2.congruent1201
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzzb
#print axioms CongruentTriangle2.congruent1202
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzzc
#print axioms CongruentTriangle2.congruent1203
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzzd
#print axioms CongruentTriangle2.congruent1204
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzze
#print axioms CongruentTriangle2.congruent1205
#print axioms CongruentTriangle2.congruent_rank2zzzzzzzzzzzzzzzzzzzzzf
