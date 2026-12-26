/-
  T330 piece 3000. found/Pnp3000 -- cell 3, step C3-7 (s3, TL6c): bounding the step count of TL terms by parts.
  cst of Pnp2971 adds up the steps of the evaluation. A recursion of k rounds whose step costs at most S costs at most
  base + k (D + S) (nrec_add_le, lrec_add_le). For natrec the round overhead is D = 31, for listrec D = 38
  (cst_natrec_le, cst_listrec_le); the case and conditional formers cost the larger branch plus a constant
  (cst_natcase_le, cst_listcase_le, cst_ite_le).
    * e_rnd, nrec_add_le, lrec_add_le, eR, eL, cst_natrec_le, cst_listrec_le, cst_natcase_le, cst_listcase_le, cst_ite_le.
  CIC dependence: none.
-/
import found.Pnp2999
namespace Found.Pnp3000
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2971 (cst)

theorem e_rnd (B k D S q : Nat) (hq : q <= B + k * (D + S)) (A : Nat) (hA : A <= S) : q + D + A <= B + (k + 1) * (D + S) := by
  have e : B + (k + 1) * (D + S) = (B + k * (D + S)) + D + S := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add_right hq D) hA

theorem nrec_add_le (B D S : Nat) (F : Nat -> Nat -> Nat) (A : Nat -> Nat) (hF : forall j q, F j q <= q + D + A j) :
    forall k, (forall j : Nat, j < k -> A j <= S) -> nrec B F k <= B + k * (D + S)
  | 0, _ => by
    show B <= B + 0 * (D + S)
    rw [Nat.zero_mul]
    exact Nat.le_refl B
  | k + 1, h => Nat.le_trans (hF k _) (e_rnd B k D S _ (nrec_add_le B D S F A hF k (fun j hj => h j (Nat.lt_succ_of_lt hj))) _ (h k (Nat.lt_succ_self k)))

theorem lrec_add_le {X : Type} (B D S : Nat) (F : X -> List X -> Nat -> Nat) (A : X -> List X -> Nat)
    (hF : forall x tl q, F x tl q <= q + D + A x tl) :
    forall l : List X, lrec True (fun x tl p => p /\ A x tl <= S) l -> lrec B F l <= B + l.length * (D + S)
  | [], _ => by
    show B <= B + 0 * (D + S)
    rw [Nat.zero_mul]
    exact Nat.le_refl B
  | x :: l, h => Nat.le_trans (hF x l _) (e_rnd B l.length D S _ (lrec_add_le B D S F A hF l h.1) _ h.2)

theorem eR (q A : Nat) : 1 + 2 + 2 + ((1 + 2 + 2 + (1 + 2) + 2 + 2 + q) + (1 + 2 + 2 + (1 + 2) + 2) + 2 + 2 + A) = q + 31 + A := by lib_nat
theorem eL (q A : Nat) : 1 + 2 + 2 + ((1 + 2 + 2 + (1 + 2) + 2 + 2 + q) + (1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2) + 2) + 2 + 2 + A) = q + 38 + A := by lib_nat

section
variable {G : List Ty}

theorem cst_natrec_le {t : Ty} (n : Tm G .nat) (z : Tm G t) (s : Tm (t :: .nat :: G) t) (r : Env G) (S : Nat)
    (hs : forall j : Nat, Nat.lt j (den n r) -> cst s (.cons (nrec (den z r) (fun i acc => den s (.cons acc (.cons i r))) j) (.cons j r)) <= S) :
    cst (.natrec n z s) r <= cst n r + 1 + 2 + 2 + ((1 + 2 + 2 + (1 + 2 + 2 + cst z r)) + Nat.mul (den n r) (31 + S)) :=
  Nat.add_le_add_left (nrec_add_le _ 31 S _ (fun j => cst s (.cons (nrec (den z r) (fun i acc => den s (.cons acc (.cons i r))) j) (.cons j r)))
    (fun _ q => Nat.le_of_eq (eR q _)) (den n r) hs) _

theorem cst_listrec_le {a t : Ty} (l : Tm G (.list a)) (z : Tm G t) (s : Tm (t :: a :: .list a :: G) t) (r : Env G) (S : Nat)
    (hs : lrec True (fun x tl p => p /\ cst s (.cons (lrec (den z r) (fun a tl acc => den s (.cons acc (.cons a (.cons tl r)))) tl)
      (.cons x (.cons tl r))) <= S) (den l r)) :
    cst (.listrec l z s) r <= cst l r + 1 + 2 + 2 + ((1 + 2 + 2 + (1 + 2 + 2 + cst z r)) + (den l r).length * (38 + S)) :=
  Nat.add_le_add_left (lrec_add_le _ 38 S _
    (fun x tl => cst s (.cons (lrec (den z r) (fun a tl acc => den s (.cons acc (.cons a (.cons tl r)))) tl) (.cons x (.cons tl r))))
    (fun _ _ q => Nat.le_of_eq (eL q _)) (den l r) hs) _

theorem cst_natcase_le {t : Ty} (n : Tm G .nat) (z : Tm G t) (s : Tm (.nat :: G) t) (r : Env G) (S : Nat)
    (hz : cst z r <= S) (hs : forall i, cst s (.cons i r) <= S) :
    cst (.natcase n z s) r <= cst n r + 1 + 2 + 2 + (S + 26) := by
  refine Nat.add_le_add_left ?_ _
  show ncase (1 + 2 + 2 + (1 + 2 + 2 + cst z r)) (fun i => 1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2 + 2 + cst s (.cons i r))) (den n r) <= S + 26
  cases (den n r : Nat) with
  | zero =>
    show 1 + 2 + 2 + (1 + 2 + 2 + cst z r) <= S + 26
    have e : 1 + 2 + 2 + (1 + 2 + 2 + cst z r) = cst z r + 10 := by lib_nat
    rw [e]
    exact Nat.add_le_add hz (Nat.le_of_ble_eq_true rfl)
  | succ i =>
    show 1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2 + 2 + cst s (.cons i r)) <= S + 26
    have e : 1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2 + 2 + cst s (.cons i r)) = cst s (.cons i r) + 17 := by lib_nat
    rw [e]
    exact Nat.add_le_add (hs i) (Nat.le_of_ble_eq_true rfl)

theorem cst_listcase_le {a t : Ty} (l : Tm G (.list a)) (z : Tm G t) (s : Tm (a :: .list a :: G) t) (r : Env G) (S : Nat)
    (hz : cst z r <= S) (hs : forall x tl, cst s (.cons x (.cons tl r)) <= S) :
    cst (.listcase l z s) r <= cst l r + 1 + 2 + 2 + (S + 30) := by
  refine Nat.add_le_add_left ?_ _
  show lcase (1 + 2 + 2 + (1 + 2 + 2 + cst z r))
    (fun x tl => 1 + 2 + 2 + (1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2) + 2 + 2 + cst s (.cons x (.cons tl r)))) (den l r) <= S + 30
  cases (den l r : List (Ty.D a)) with
  | nil =>
    show 1 + 2 + 2 + (1 + 2 + 2 + cst z r) <= S + 30
    have e : 1 + 2 + 2 + (1 + 2 + 2 + cst z r) = cst z r + 10 := by lib_nat
    rw [e]
    exact Nat.add_le_add hz (Nat.le_of_ble_eq_true rfl)
  | cons x tl =>
    show 1 + 2 + 2 + (1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2) + 2 + 2 + cst s (.cons x (.cons tl r))) <= S + 30
    have e : 1 + 2 + 2 + (1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2) + 2 + 2 + cst s (.cons x (.cons tl r))) = cst s (.cons x (.cons tl r)) + 24 := by lib_nat
    rw [e]
    exact Nat.add_le_add (hs x tl) (Nat.le_of_ble_eq_true rfl)

theorem cst_ite_le {t : Ty} (c : Tm G .bool) (x y : Tm G t) (r : Env G) (S : Nat) (hx : cst x r <= S) (hy : cst y r <= S) :
    cst (.ite c x y) r <= cst c r + 2 + S := by
  refine Nat.add_le_add_left ?_ _
  show bite (cst x r) (cst y r) (den c r) <= S
  cases den c r
  · exact hy
  · exact hx

end

end Found.Pnp3000

#print axioms Found.Pnp3000.e_rnd
#print axioms Found.Pnp3000.nrec_add_le
#print axioms Found.Pnp3000.lrec_add_le
#print axioms Found.Pnp3000.eR
#print axioms Found.Pnp3000.eL
#print axioms Found.Pnp3000.cst_natrec_le
#print axioms Found.Pnp3000.cst_listrec_le
#print axioms Found.Pnp3000.cst_natcase_le
#print axioms Found.Pnp3000.cst_listcase_le
#print axioms Found.Pnp3000.cst_ite_le
