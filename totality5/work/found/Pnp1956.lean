/-
  T330 piece 1956. found/Pnp1956 -- the whole checker program as one instruction list (route (a)-2, concrete
  checker H10-l, q_layout): from o0 the start PreAt, a push, the loop head LoopAt, the first item check ItemAtP3o,
  the order check OrdAt, the step JStepAt, the cover start CovPreAt, the cover loop CovLoopAt, the second item
  check ItemAtSo, the skip check SkAllAt and the accept check AccAt (layouts Pnp1930 -- Pnp1954). q_layout gives,
  from a program holding the list, the eleven top layout facts of the checker step chk_stepZ (Pnp1914) at shared
  labels, as one existential statement.

  endP3, endSo, ExV, Ex2V, QL, q_layout.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1954
import found.Pnp1952
import found.Pnp1950
import found.Pnp1941
import found.Pnp1933
import found.Pnp1931
import found.Pnp1955
import found.Pnp1914

namespace Found.Pnp1956

set_option autoImplicit false

open Found.Pnp774 (IIns inthI)
open Found.Pnp1921 (CodeAt)

theorem endP3 (o k R M u T Nn S t v K L0 B D D2 : Nat) (C0 C1 Ps K0 P1 P2 Hh psO psG : Nat -> List Bool)
    (Pg : List IIns) (ps psPd : List Bool) (Q0 X1 X2 Y0 Q1 Y2 Cl Z0 Z2 : Nat -> List Bool)
    (hD : forall i, 2 * (Hh i).length + 2 * (Ps i).length + (K0 i).length + (P1 i).length + (P2 i).length +
      3 * (C0 i).length + 3 * (C1 i).length + 1938 = D)
    (hD2 : forall r, Found.Pnp1953.cLen (Q0 r) (X1 r) (X2 r) (Y0 r) (Q1 r) (Y2 r) (Cl r) (Z0 r) (Z2 r) +
      (2 * (psG r).length + (psO r).length + 292) = D2) :
    o + (Found.Pnp1954.ItemP3oL o k R M u T Nn S t v K L0 B D D2 C0 C1 Ps K0 P1 P2 Hh psO psG Pg ps psPd Q0 X1 X2 Y0 Q1 Y2 Cl Z0 Z2).length
      = Found.Pnp1954.e1I o D T ps psPd Pg + D2 * T := by
  unfold Found.Pnp1954.ItemP3oL Found.Pnp1954.e1I Found.Pnp1954.obI Found.Pnp1954.loI Found.Pnp1951.RecsL Found.Pnp1953.OutAllL
  rewrite [Found.Pnp668.len_app, Found.Pnp1930.ItemHdAtL_len, Found.Pnp668.len_app, Found.Pnp1930.PcLdAtL_len,
    Found.Pnp668.len_app, Found.Pnp1930.PredChkAtL_len, Found.Pnp668.len_app, Found.Pnp1929.LeAtL_len,
    Found.Pnp668.len_app, Found.Pnp1932.famL_len _ _ _ _ (Found.Pnp1951.recE_len k R T Nn D C0 C1 Ps K0 P1 P2 Hh hD),
    Found.Pnp668.len_app, Found.Pnp1937.SimPAtL_len,
    Found.Pnp1932.famL_len _ _ _ _ (Found.Pnp1953.outE_len k R B T Nn D2 Q0 X1 X2 Y0 Q1 Y2 Cl Z0 Z2 psO psG hD2)]
  nat_lin

theorem endSo (o k R M u T Nn S t v K L0 B D D2 : Nat) (C0 C1 Ps K0 P1 P2 Hh psO psG : Nat -> List Bool)
    (Pg : List IIns) (ps psPd : List Bool) (Q0 X1 X2 Y0 Q1 Y2 Cl Z0 Z2 : Nat -> List Bool)
    (hD : forall i, 2 * (Hh i).length + 2 * (Ps i).length + (K0 i).length + (P1 i).length + (P2 i).length +
      3 * (C0 i).length + 3 * (C1 i).length + 1938 = D)
    (hD2 : forall r, Found.Pnp1945.cLen (Q0 r) (X1 r) (X2 r) (Y0 r) (Q1 r) (Y2 r) (Cl r) (Z0 r) (Z2 r) +
      (2 * (psG r).length + (psO r).length + 292) = D2) :
    o + (Found.Pnp1952.ItemSoL o k R M u T Nn S t v K L0 B D D2 C0 C1 Ps K0 P1 P2 Hh psO psG Pg ps psPd Q0 X1 X2 Y0 Q1 Y2 Cl Z0 Z2).length
      = Found.Pnp1952.e1I o D T ps psPd Pg + D2 * T := by
  unfold Found.Pnp1952.ItemSoL Found.Pnp1952.e1I Found.Pnp1952.obI Found.Pnp1952.loI Found.Pnp1951.RecsL Found.Pnp1945.OutAllL
  rewrite [Found.Pnp668.len_app, Found.Pnp1930.ItemHdAtL_len, Found.Pnp668.len_app, Found.Pnp1930.PcLdAtL_len,
    Found.Pnp668.len_app, Found.Pnp1930.PredChkAtL_len, Found.Pnp668.len_app, Found.Pnp1929.LeAtL_len,
    Found.Pnp668.len_app, Found.Pnp1932.famL_len _ _ _ _ (Found.Pnp1951.recE_len k R T Nn D C0 C1 Ps K0 P1 P2 Hh hD),
    Found.Pnp668.len_app, Found.Pnp1937.SimPAtL_len,
    Found.Pnp1932.famL_len _ _ _ _ (Found.Pnp1945.outE_len k R B T Nn D2 Q0 X1 X2 Y0 Q1 Y2 Cl Z0 Z2 psO psG hD2)]
  nat_lin


/-- Start of the cover part (after the order check and the step). -/
def ExV (o0 D D2 T : Nat) (ps psPd : List Bool) (Pg : List IIns) : Nat := Found.Pnp1954.e1I (o0 + 107) D T ps psPd Pg + D2 * T + 50 + 67

/-- Start of the second item check (after the cover loop). -/
def Ex2V (o0 D D2 T P K : Nat) (ps psPd : List Bool) (Pg : List IIns) : Nat :=
  ExV o0 D D2 T ps psPd Pg + 152 + (1 + 1 + 25 * 1 + (239 + (P + 272) * (2 * K)) + 1 + 15 + 1)

/-- The whole checker program as one list. -/
def QL (o0 k R WS SS Kc F_c M u T Nn S t vr Kt L0 Bc D D2 Pv R2 Jv Jn Rc R4 R5 R6 WS2 RS WC QB Qs Cnt PJs nJs Nn2 P K Nn_2 DS a Yacc : Nat)
    (Wps Ps psK P1 P2 X1 X2 Y0 Y2 Z0 Z2 : Nat -> List Bool) (Pg : List IIns) (ps psPd : List Bool) : List IIns :=
  Found.Pnp1930.PreAtL o0 k R WS SS Kc (o0 + 104) ++
  ((.base (.push F_c true)) ::
  (Found.Pnp1931.LoopAtL (o0 + 105) Kc (ExV o0 D D2 T ps psPd Pg) (o0 + 107) ++
  (Found.Pnp1954.ItemP3oL (o0 + 107) k R M u T Nn S t vr Kt L0 Bc D D2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps Pg ps psPd psK X1 X2 Y0 P1 Y2 (fun r => Wps (2 * r + 0)) Z0 Z2 ++
  (Found.Pnp1931.OrdAtL (Found.Pnp1954.e1I (o0 + 107) D T ps psPd Pg + D2 * T) R F_c Pv Nn (Found.Pnp1954.e1I (o0 + 107) D T ps psPd Pg + D2 * T + 50) ++
  (Found.Pnp1931.JStepAtL (Found.Pnp1954.e1I (o0 + 107) D T ps psPd Pg + D2 * T + 50) k R R2 Jv Jn (o0 + 105 + 1) Nn ++
  (Found.Pnp1933.CovPreAtL (ExV o0 D D2 T ps psPd Pg) k Rc R4 R5 R6 WS2 RS WC QB Qs Cnt ++
  (Found.Pnp1941.CovLoopAtL ((ExV o0 D D2 T ps psPd Pg) + 152) k Rc R4 R5 R6 PJs nJs Qs Cnt (Ex2V o0 D D2 T P K ps psPd Pg) Nn2 P (2 * K) Wps ++
  (Found.Pnp1952.ItemSoL (Ex2V o0 D D2 T P K ps psPd Pg) k R M u T Nn_2 S t vr Kt L0 Bc D D2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps Pg ps psPd psK X1 X2 Y0 P1 Y2 (fun r => Wps (2 * r + 0)) Z0 Z2 ++
  (Found.Pnp1950.SkAllL (Found.Pnp1952.e1I (Ex2V o0 D D2 T P K ps psPd Pg) D T ps psPd Pg + D2 * T) k (R + 24) Nn_2 DS K psK P1 P2 Ps ++
  Found.Pnp1933.AccAtL (Found.Pnp1952.e1I (Ex2V o0 D D2 T P K ps psPd Pg) D T ps psPd Pg + D2 * T + DS * K) a k (R + 24 + 5) (R + 24) (R + 24 + 6) (R + 24 + 13) (R + 24 + 14) (R + 24 + 15) (R + 24 + 16) (R + 24 + 17) Yacc Nn_2 ps)))))))))

theorem q_layout (q : List IIns) (o0 k R WS SS Kc F_c M u T Nn S t vr Kt L0 Bc D D2 Pv R2 Jv Jn Rc R4 R5 R6 WS2 RS WC QB Qs Cnt PJs nJs Nn2 P K Nn_2 DS a Yacc : Nat)
    (Wps Ps psK P1 P2 X1 X2 Y0 Y2 Z0 Z2 : Nat -> List Bool) (Pg : List IIns) (ps psPd : List Bool)
    (hD : forall i, 2 * (P1 i).length + 2 * (Ps i).length + (psK i).length + (P1 i).length + (P2 i).length +
      3 * (Wps (2 * i + 0)).length + 3 * (Wps (2 * i + 1)).length + 1938 = D)
    (hN1 : forall i, i < T -> Nat.beq ((Found.Pnp1954.obI (o0 + 107) ps psPd Pg + D * i + 2 * (P1 i).length + (psK i).length + (P1 i).length +
      (P2 i).length + 2 * (Wps (2 * i + 0)).length + 2 * (Wps (2 * i + 1)).length + 1431) + 47) Nn = false)
    (hN2 : forall i, i < T -> Nat.beq ((Found.Pnp1952.obI (Ex2V o0 D D2 T P K ps psPd Pg) ps psPd Pg + D * i + 2 * (P1 i).length + (psK i).length + (P1 i).length +
      (P2 i).length + 2 * (Wps (2 * i + 0)).length + 2 * (Wps (2 * i + 1)).length + 1431) + 47) Nn_2 = false)
    (hD2 : forall r, Found.Pnp1953.cLen (psK r) (X1 r) (X2 r) (Y0 r) (P1 r) (Y2 r) (Wps (2 * r + 0)) (Z0 r) (Z2 r) +
      (2 * (Ps r).length + (Wps (2 * r + 0)).length + 292) = D2)
    (hD2b : forall r, Found.Pnp1945.cLen (psK r) (X1 r) (X2 r) (Y0 r) (P1 r) (Y2 r) (Wps (2 * r + 0)) (Z0 r) (Z2 r) +
      (2 * (Ps r).length + (Wps (2 * r + 0)).length + 292) = D2)
    (hP : forall d, (Wps d).length = P)
    (hDS : forall r, 2 * (psK r).length + 2 * (P1 r).length + 2 * (P2 r).length + (Ps r).length + 631 = DS)
    (h : CodeAt q o0 (QL o0 k R WS SS Kc F_c M u T Nn S t vr Kt L0 Bc D D2 Pv R2 Jv Jn Rc R4 R5 R6 WS2 RS WC QB Qs Cnt PJs nJs Nn2 P K Nn_2 DS a Yacc Wps Ps psK P1 P2 X1 X2 Y0 Y2 Z0 Z2 Pg ps psPd)) :
    Exists fun (hp0 : Nat) => Exists fun (h_c : Nat) => Exists fun (ed : Nat) => Exists fun (oi : Nat) =>
    Exists fun (b1 : Nat) => Exists fun (b2 : Nat) => Exists fun (b3 : Nat) => Exists fun (b4 : Nat) => Exists fun (b5 : Nat) =>
    Exists fun (a1 : Nat) => Exists fun (a2 : Nat) => Exists fun (a3 : Nat) => Exists fun (a4 : Nat) => Exists fun (e0 : Nat) =>
    Exists fun (ob : Nat -> Nat) => Exists fun (wB : Nat) => Exists fun (E : Nat) => Exists fun (e1 : Nat) =>
    Exists fun (Z : Nat) => Exists fun (ee : Nat) => Exists fun (pa1 : Nat) => Exists fun (pa2 : Nat) => Exists fun (Yc : Nat) =>
    Exists fun (pd0 : Nat) => Exists fun (po1 : Nat) => Exists fun (qa1 : Nat) => Exists fun (qa2 : Nat) =>
    Exists fun (qY1 : Nat) => Exists fun (qY2 : Nat) => Exists fun (qY3 : Nat) => Exists fun (lo : Nat) =>
    Exists fun (d1 : Nat) => Exists fun (d2 : Nat) => Exists fun (dc : Nat) => Exists fun (d3 : Nat) => Exists fun (d4 : Nat) =>
    Exists fun (j0 : Nat) => Exists fun (j1 : Nat) => Exists fun (jc : Nat) => Exists fun (jo : Nat) => Exists fun (j3 : Nat) =>
    Exists fun (j4 : Nat) => Exists fun (j5 : Nat) => Exists fun (j6 : Nat) => Exists fun (Ex : Nat) =>
    Exists fun (cb : Nat -> Nat) => Exists fun (Ex2 : Nat) => Exists fun (ca1 : Nat) => Exists fun (ca2 : Nat) =>
    Exists fun (cnx : Nat) => Exists fun (cD : Nat -> Nat) => Exists fun (cL : Nat -> Nat -> Nat) => Exists fun (cA : Nat -> Nat) =>
    Exists fun (a1_2 : Nat) => Exists fun (a2_2 : Nat) => Exists fun (a3_2 : Nat) => Exists fun (a4_2 : Nat) => Exists fun (e0_2 : Nat) =>
    Exists fun (ob_2 : Nat -> Nat) => Exists fun (wB_2 : Nat) => Exists fun (E_2 : Nat) => Exists fun (e1_2 : Nat) =>
    Exists fun (Z_2 : Nat) => Exists fun (ee_2 : Nat) => Exists fun (pa1_2 : Nat) => Exists fun (pa2_2 : Nat) => Exists fun (Yc_2 : Nat) =>
    Exists fun (pd0_2 : Nat) => Exists fun (po1_2 : Nat) => Exists fun (qa1_2 : Nat) => Exists fun (qa2_2 : Nat) =>
    Exists fun (qY1_2 : Nat) => Exists fun (qY2_2 : Nat) => Exists fun (qY3_2 : Nat) => Exists fun (lo_2 : Nat) =>
    Exists fun (aa1 : Nat) => Exists fun (aa2 : Nat) =>
      Found.Pnp1440.PreAt q o0 k R WS SS Kc b1 b2 b3 b4 b5 hp0 /\
      inthI q hp0 = some (.base (.push F_c true)) /\ hp0 + 1 = h_c /\
      Found.Pnp1438.LoopAt q h_c Kc Ex oi ed /\
      Found.Pnp1600.ItemAtP3o q oi k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps Pg vr Z ee Kt pa1 pa2 Yc ps
        L0 pd0 po1 qa1 qa2 qY1 qY2 qY3 lo psPd Bc psK P1 (fun r => Wps (2 * r + 0)) /\
      Found.Pnp1443.OrdAt q (e1 + D2 * T) R F_c Pv d1 d2 dc d3 d4 Nn j0 /\
      Found.Pnp1447.JStepAt q j0 k R R2 Jv Jn ed Nn j1 jc jo j3 j4 j5 j6 /\
      Found.Pnp1463.CovPreAt q Ex k Rc R4 R5 R6 WS2 RS WC QB Qs Cnt cb /\
      Found.Pnp1462.CovLoopAt q (cb 11) k Rc R4 R5 R6 PJs nJs Qs Cnt Ex2 Nn2 ca1 ca2 cnx cD Wps cL (2 * K) cA /\
      Found.Pnp1601.ItemAtSo q Ex2 k R M u a1_2 a2_2 a3_2 a4_2 e0_2 ob_2 T Nn_2 S t wB_2 E_2 e1_2 D2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps Pg vr Z_2 ee_2 Kt
        pa1_2 pa2_2 Yc_2 ps L0 pd0_2 po1_2 qa1_2 qa2_2 qY1_2 qY2_2 qY3_2 lo_2 psPd Bc psK P1 (fun r => Wps (2 * r + 0)) /\
      Found.Pnp1543.SkAllAt q (e1_2 + D2 * T) DS k (R + 24) Nn_2 K psK P1 P2 Ps /\
      Found.Pnp1552.AccAt q (e1_2 + D2 * T + DS * K) a k (R + 24 + 5) (R + 24) (R + 24 + 6) (R + 24 + 13) (R + 24 + 14) (R + 24 + 15) (R + 24 + 16) (R + 24 + 17) aa1 aa2 Yacc Nn_2 ps := by
  have s0 := Found.Pnp1929.code_app q o0 _ _ h
  have r1 := Found.Pnp1929.code_eq q _ (o0 + 104) _ (by rewrite [Found.Pnp1930.PreAtL_len]; rfl) s0.2
  have s1 := Found.Pnp1929.code_cons q (o0 + 104) _ _ r1
  have r2 := Found.Pnp1929.code_eq q _ (o0 + 105) _ (by nat_lin) s1.2
  have s2 := Found.Pnp1929.code_app q (o0 + 105) _ _ r2
  have r3 := Found.Pnp1929.code_eq q _ (o0 + 107) _ (by rewrite [Found.Pnp1931.LoopAtL_len]; nat_lin) s2.2
  have s3 := Found.Pnp1929.code_app q (o0 + 107) _ _ r3
  have r4 := Found.Pnp1929.code_eq q _ (Found.Pnp1954.e1I (o0 + 107) D T ps psPd Pg + D2 * T) _
    (endP3 (o0 + 107) k R M u T Nn S t vr Kt L0 Bc D D2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps Pg ps psPd psK X1 X2 Y0 P1 Y2 (fun r => Wps (2 * r + 0)) Z0 Z2 hD hD2) s3.2
  have s4 := Found.Pnp1929.code_app q (Found.Pnp1954.e1I (o0 + 107) D T ps psPd Pg + D2 * T) _ _ r4
  have r5 := Found.Pnp1929.code_eq q _ (Found.Pnp1954.e1I (o0 + 107) D T ps psPd Pg + D2 * T + 50) _ (by rewrite [Found.Pnp1931.OrdAtL_len]; rfl) s4.2
  have s5 := Found.Pnp1929.code_app q (Found.Pnp1954.e1I (o0 + 107) D T ps psPd Pg + D2 * T + 50) _ _ r5
  have r6 := Found.Pnp1929.code_eq q _ (ExV o0 D D2 T ps psPd Pg) _ (by rewrite [Found.Pnp1931.JStepAtL_len]; rfl) s5.2
  have s6 := Found.Pnp1929.code_app q (ExV o0 D D2 T ps psPd Pg) _ _ r6
  have r7 := Found.Pnp1929.code_eq q _ ((ExV o0 D D2 T ps psPd Pg) + 152) _ (by rewrite [Found.Pnp1933.CovPreAtL_len]; rfl) s6.2
  have s7 := Found.Pnp1929.code_app q ((ExV o0 D D2 T ps psPd Pg) + 152) _ _ r7
  have r8 := Found.Pnp1929.code_eq q _ (Ex2V o0 D D2 T P K ps psPd Pg) _
    (by rewrite [Found.Pnp1941.CovLoopAtL_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP]; rfl) s7.2
  have s8 := Found.Pnp1929.code_app q (Ex2V o0 D D2 T P K ps psPd Pg) _ _ r8
  have r9 := Found.Pnp1929.code_eq q _ (Found.Pnp1952.e1I (Ex2V o0 D D2 T P K ps psPd Pg) D T ps psPd Pg + D2 * T) _
    (endSo (Ex2V o0 D D2 T P K ps psPd Pg) k R M u T Nn_2 S t vr Kt L0 Bc D D2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps Pg ps psPd psK X1 X2 Y0 P1 Y2 (fun r => Wps (2 * r + 0)) Z0 Z2 hD hD2b) s8.2
  have s9 := Found.Pnp1929.code_app q (Found.Pnp1952.e1I (Ex2V o0 D D2 T P K ps psPd Pg) D T ps psPd Pg + D2 * T) _ _ r9
  have r10 := Found.Pnp1929.code_eq q _ (Found.Pnp1952.e1I (Ex2V o0 D D2 T P K ps psPd Pg) D T ps psPd Pg + D2 * T + DS * K) _
    (by unfold Found.Pnp1950.SkAllL; rewrite [Found.Pnp1932.famL_len _ _ _ _
      (Found.Pnp1950.skE_len k (R + 24) Nn_2 DS psK P1 P2 Ps hDS)]; rfl) s9.2
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    Found.Pnp1930.PreAt_of_code q o0 k R WS SS Kc (o0 + 104) s0.1,
    s1.1, rfl,
    Found.Pnp1931.LoopAt_of_code q (o0 + 105) Kc (ExV o0 D D2 T ps psPd Pg) (o0 + 107) s2.1,
    Found.Pnp1954.ItemAtP3o_of_code q (o0 + 107) k R M u T Nn S t vr Kt L0 Bc D D2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps Pg ps psPd psK X1 X2 Y0 P1 Y2 (fun r => Wps (2 * r + 0)) Z0 Z2 hD hN1 hD2 s3.1,
    Found.Pnp1931.OrdAt_of_code q (Found.Pnp1954.e1I (o0 + 107) D T ps psPd Pg + D2 * T) R F_c Pv Nn (Found.Pnp1954.e1I (o0 + 107) D T ps psPd Pg + D2 * T + 50) s4.1,
    Found.Pnp1931.JStepAt_of_code q (Found.Pnp1954.e1I (o0 + 107) D T ps psPd Pg + D2 * T + 50) k R R2 Jv Jn (o0 + 105 + 1) Nn s5.1,
    Found.Pnp1933.CovPreAt_of_code q (ExV o0 D D2 T ps psPd Pg) k Rc R4 R5 R6 WS2 RS WC QB Qs Cnt s6.1,
    Found.Pnp1941.CovLoopAt_of_code q ((ExV o0 D D2 T ps psPd Pg) + 152) k Rc R4 R5 R6 PJs nJs Qs Cnt (Ex2V o0 D D2 T P K ps psPd Pg) Nn2 P (2 * K) Wps hP s7.1,
    Found.Pnp1952.ItemAtSo_of_code q (Ex2V o0 D D2 T P K ps psPd Pg) k R M u T Nn_2 S t vr Kt L0 Bc D D2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps Pg ps psPd psK X1 X2 Y0 P1 Y2 (fun r => Wps (2 * r + 0)) Z0 Z2 hD hN2 hD2b s8.1,
    Found.Pnp1950.SkAllAt_of_code q (Found.Pnp1952.e1I (Ex2V o0 D D2 T P K ps psPd Pg) D T ps psPd Pg + D2 * T) k (R + 24) Nn_2 DS K psK P1 P2 Ps hDS s9.1,
    Found.Pnp1933.AccAt_of_code q (Found.Pnp1952.e1I (Ex2V o0 D D2 T P K ps psPd Pg) D T ps psPd Pg + D2 * T + DS * K) a k (R + 24 + 5) (R + 24) (R + 24 + 6) (R + 24 + 13) (R + 24 + 14) (R + 24 + 15) (R + 24 + 16) (R + 24 + 17) Yacc Nn_2 ps r10⟩

end Found.Pnp1956

#print axioms Found.Pnp1956.endP3
#print axioms Found.Pnp1956.endSo
#print axioms Found.Pnp1956.ExV
#print axioms Found.Pnp1956.Ex2V
#print axioms Found.Pnp1956.QL
#print axioms Found.Pnp1956.q_layout
