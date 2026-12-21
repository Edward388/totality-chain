/-
  T330 piece 2178. found/Pnp2178 -- the length of the verifier list (route (a)-2, concrete checker H10 step
  (v), part (E6) F6d). ql_end: the verifier list QL (Pnp1956) held from o0 ends at the end of its accept
  part, e1I (Ex2V ...) + D2 T + DS K + (a + |ps| + 62); the end does not involve the labels Nn, Nn2, Nn_2.
  It follows the same piece lengths as q_layout (Pnp1956).

  shift1, ql_end.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2177

namespace Found.Pnp2178

set_option autoImplicit false

open Found.Pnp774 (IIns)
open Found.Pnp1956 (ExV Ex2V)

theorem shift1 (a b : Nat) : a + (b + 1) = a + 1 + b := by
  rw [Nat.add_assoc, Nat.add_comm 1 b]

theorem ql_end (o0 k R WS SS Kc F_c M u T Nn S t vr Kt L0 Bc D D2 Pv R2 Jv Jn Rc R4 R5 R6 WS2 RS WC QB Qs Cnt PJs nJs Nn2 P K Nn_2 DS a Yacc : Nat)
    (Wps Ps psK P1 P2 X1 X2 Y0 Y2 Z0 Z2 : Nat -> List Bool) (Pg : List IIns) (ps psPd : List Bool)
    (hD : forall i, 2 * (P1 i).length + 2 * (Ps i).length + (psK i).length + (P1 i).length + (P2 i).length +
      3 * (Wps (2 * i + 0)).length + 3 * (Wps (2 * i + 1)).length + 1938 = D)
    (hD2 : forall r, Found.Pnp1953.cLen (psK r) (X1 r) (X2 r) (Y0 r) (P1 r) (Y2 r) (Wps (2 * r + 0)) (Z0 r) (Z2 r) +
      (2 * (Ps r).length + (Wps (2 * r + 0)).length + 292) = D2)
    (hD2b : forall r, Found.Pnp1945.cLen (psK r) (X1 r) (X2 r) (Y0 r) (P1 r) (Y2 r) (Wps (2 * r + 0)) (Z0 r) (Z2 r) +
      (2 * (Ps r).length + (Wps (2 * r + 0)).length + 292) = D2)
    (hP : forall d, (Wps d).length = P)
    (hDS : forall r, 2 * (psK r).length + 2 * (P1 r).length + 2 * (P2 r).length + (Ps r).length + 631 = DS) :
    o0 + (Found.Pnp1956.QL o0 k R WS SS Kc F_c M u T Nn S t vr Kt L0 Bc D D2 Pv R2 Jv Jn Rc R4 R5 R6 WS2 RS WC QB Qs Cnt PJs nJs Nn2 P K Nn_2 DS a Yacc Wps Ps psK P1 P2 X1 X2 Y0 Y2 Z0 Z2 Pg ps psPd).length =
      Found.Pnp1952.e1I (Ex2V o0 D D2 T P K ps psPd Pg) D T ps psPd Pg + D2 * T + DS * K + (a + ps.length + 62) := by
  unfold Found.Pnp1956.QL
  rw [Found.Pnp668.len_app, <- Nat.add_assoc,
    (by rewrite [Found.Pnp1930.PreAtL_len]; rfl : o0 + (Found.Pnp1930.PreAtL o0 k R WS SS Kc (o0 + 104)).length = o0 + 104),
    Found.Pnp2168.len_cons, shift1]
  show o0 + 105 + _ = _
  rw [Found.Pnp668.len_app, <- Nat.add_assoc,
    (by rewrite [Found.Pnp1931.LoopAtL_len]; rfl : o0 + 105 + (Found.Pnp1931.LoopAtL (o0 + 105) Kc (ExV o0 D D2 T ps psPd Pg) (o0 + 107)).length = o0 + 107),
    Found.Pnp668.len_app, <- Nat.add_assoc,
    Found.Pnp1956.endP3 (o0 + 107) k R M u T Nn S t vr Kt L0 Bc D D2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1
      (fun r => Wps (2 * r + 0)) Ps Pg ps psPd psK X1 X2 Y0 P1 Y2 (fun r => Wps (2 * r + 0)) Z0 Z2 hD hD2,
    Found.Pnp668.len_app, <- Nat.add_assoc, Found.Pnp1931.OrdAtL_len]
  show Found.Pnp1954.e1I (o0 + 107) D T ps psPd Pg + D2 * T + 50 + _ = _
  rw [Found.Pnp668.len_app, <- Nat.add_assoc,
    (by rewrite [Found.Pnp1931.JStepAtL_len]; rfl : Found.Pnp1954.e1I (o0 + 107) D T ps psPd Pg + D2 * T + 50 +
      (Found.Pnp1931.JStepAtL (Found.Pnp1954.e1I (o0 + 107) D T ps psPd Pg + D2 * T + 50) k R R2 Jv Jn (o0 + 105 + 1) Nn).length = ExV o0 D D2 T ps psPd Pg),
    Found.Pnp668.len_app, <- Nat.add_assoc, Found.Pnp1933.CovPreAtL_len, Found.Pnp668.len_app, <- Nat.add_assoc,
    (by rewrite [Found.Pnp1941.CovLoopAtL_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP]; rfl : ExV o0 D D2 T ps psPd Pg + 152 +
      (Found.Pnp1941.CovLoopAtL ((ExV o0 D D2 T ps psPd Pg) + 152) k Rc R4 R5 R6 PJs nJs Qs Cnt (Ex2V o0 D D2 T P K ps psPd Pg) Nn2 P (2 * K) Wps).length =
      Ex2V o0 D D2 T P K ps psPd Pg),
    Found.Pnp668.len_app, <- Nat.add_assoc,
    Found.Pnp1956.endSo (Ex2V o0 D D2 T P K ps psPd Pg) k R M u T Nn_2 S t vr Kt L0 Bc D D2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1))
      Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps Pg ps psPd psK X1 X2 Y0 P1 Y2 (fun r => Wps (2 * r + 0)) Z0 Z2 hD hD2b,
    Found.Pnp668.len_app, <- Nat.add_assoc,
    (by unfold Found.Pnp1950.SkAllL; rewrite [Found.Pnp1932.famL_len _ _ _ _ (Found.Pnp1950.skE_len k (R + 24) Nn_2 DS psK P1 P2 Ps hDS)]; rfl :
      Found.Pnp1952.e1I (Ex2V o0 D D2 T P K ps psPd Pg) D T ps psPd Pg + D2 * T +
      (Found.Pnp1950.SkAllL (Found.Pnp1952.e1I (Ex2V o0 D D2 T P K ps psPd Pg) D T ps psPd Pg + D2 * T) k (R + 24) Nn_2 DS K psK P1 P2 Ps).length =
      Found.Pnp1952.e1I (Ex2V o0 D D2 T P K ps psPd Pg) D T ps psPd Pg + D2 * T + DS * K),
    Found.Pnp1933.AccAtL_len]

end Found.Pnp2178

#print axioms Found.Pnp2178.ql_end
#print axioms Found.Pnp2178.shift1
