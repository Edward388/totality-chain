/-
  T333 piece Mot72. found/Mot72 -- over a field, a polynomial of length at most k with k distinct
  roots is zero (root counting; toward elimination with several polynomials).

  If h vanishes at the distinct points r, r_1, ..., then h = (x - r) q with q = quot r h (Mot69
  root_factor) and q has one coefficient less; at every other point a, 0 = h(a) = (a - r) q(a)
  (ev_lin, sub_mul) and a - r /= 0 (sub_ne), so q vanishes at r_1, ... and is zero by induction;
  hence h = (x - r) 0 = 0 (roots_zero).
    * Dst; sub_mul, sub_ne, roots_zero.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot71

namespace Found.Mot72

open DetChain (add_zero' mul_zero neg_mul_left right_distrib neg_unique neg_neg')
open Found.Mot1 (Fld)
open Found.Mot53 (evalU)
open Found.Mot57 (coef Ext ext_refl ext_trans)
open Found.Mot65 (mul_eq_zero)
open Found.Mot69 (lin quot root_factor len_quot lin_congr ev_ext)
open Found.Mot70 (ev_lin lin_nil len0)

section
variable {R : Type} (F : Fld R)

/-- Pairwise distinct. -/
def Dst : List R -> Prop
  | [] => True
  | a :: L => (forall b, b ∈ L -> a = b -> False) /\ Dst L

theorem sub_mul (a r q : R) : F.add (F.neg (F.mul r q)) (F.mul a q) = F.mul (F.add a (F.neg r)) q := by
  rw [right_distrib, neg_mul_left, F.add_comm]

theorem sub_ne (a r : R) (h : a = r -> False) : F.add a (F.neg r) = F.zero -> False := fun e => by
  apply h
  rw [neg_unique F.toCRing _ _ e, neg_neg']

/-- At most |L| coefficients and vanishing on the distinct points L: zero. -/
theorem roots_zero : forall (L h : List R), Dst L -> h.length <= L.length ->
    (forall a, a ∈ L -> evalU F.toCRing a h = F.zero) -> Ext F.toCRing h []
  | [], h, _, hl, _ => by
    rw [len0 h (Nat.eq_zero_of_le_zero hl)]
    exact ext_refl F.toCRing []
  | r :: L, h, hd, hl, hz => by
    cases len_quot F.toCRing r h with
    | inr e =>
      rw [e]
      exact ext_refl F.toCRing []
    | inl e =>
      have hf := root_factor F.toCRing r h (hz r (List.Mem.head _))
      have hq : Ext F.toCRing (quot F.toCRing r h) [] :=
        roots_zero L _ hd.2 (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq e) hl)) (fun a ha => by
          have t := hz a (List.Mem.tail _ ha)
          rw [ev_ext F.toCRing a _ _ hf, ev_lin, sub_mul] at t
          exact mul_eq_zero F _ _ (sub_ne F a r (fun e' => hd.1 a ha e'.symm)) t)
      exact ext_trans F.toCRing _ _ _ hf (ext_trans F.toCRing _ _ _ (lin_congr F.toCRing r _ _ hq) (lin_nil F r))

end

end Found.Mot72

#print axioms Found.Mot72.sub_mul
#print axioms Found.Mot72.sub_ne
#print axioms Found.Mot72.roots_zero
