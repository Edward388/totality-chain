/-
  ym/AVs — T45, G54 infrastructure: inner products of sums of left shifts of x.
    vsum l i = Σ_{a∈l} x(i+a),   pr a b = ⟨x(·+a), x(·+b)⟩ over [0, L+m) = R_{|a−b|} − Σ_{i<min(a,b)} x_i x_{i+|a−b|}
    ip_vsum: ⟨vsum l₁, vsum l₂⟩ = Σ_{a∈l₁} Σ_{b∈l₂} pr a b.
  Used by generated fixed-n proofs of (A). Lean 4 core only, no axioms.
-/
import ym.A2Ip

namespace AVs

open YMChain QBinom CgWindow A1Ip A2Ip

variable {R : Type} (K : DetChain.CRing R) (x : Nat → R) (L : Nat) (hz : ∀ t, L ≤ t → x t = K.zero)

def vsum : List Nat → Nat → R
  | [], _ => K.zero
  | a :: l, i => K.add (x (i + a)) (vsum l i)

/-- ⟨x(·+a), x(·+a+k)⟩ value -/
def pv (a k : Nat) : R := K.add (Rk K x L k) (K.neg (Bs K x k a))

/-- pair value for an ordered pair given as (min, gap) both ways -/
def pr (a b : Nat) : R := if a ≤ b then pv K x L a (b - a) else pv K x L b (a - b)

def psum (l1 l2 : List Nat) : R :=
  l1.foldr (fun a acc => K.add (l2.foldr (fun b acc2 => K.add (pr K x L a b) acc2) K.zero) acc) K.zero

theorem sub_self_add (a k : Nat) : (a + k) - a = k := LibBinom.sub_add_self a k

include hz in
theorem ip_pair (a b m : Nat) : ip K (fun i => x (i + a)) (fun i => x (i + b)) (L + m) = pr K x L a b := by
  unfold pr
  cases Nat.lt_or_ge b a with
  | inr h =>
    rw [ite_eq_left h]
    have ⟨k, hk⟩ := Nat.le.dest h
    subst hk
    rw [sub_self_add]
    exact Rg K x L hz k a m _ _ (fun i => rfl) (fun i => by rw [show i + (a + k) = i + a + k by lib_nat])
  | inl h =>
    rw [ite_eq_right (Nat.not_le_of_gt h)]
    have ⟨k, hk⟩ := Nat.le.dest h
    subst hk
    rw [show b + 1 + k - b = k + 1 by rw [show b + 1 + k = b + (k + 1) by lib_nat]; exact sub_self_add b (k + 1), ip_comm]
    exact Rg K x L hz (k + 1) b m _ _ (fun i => rfl) (fun i => by rw [show i + (b + 1 + k) = i + b + (k + 1) by lib_nat])

theorem ip_nil_l (g : Nat → R) (n : Nat) : ip K (vsum K x []) g n = K.zero := by
  unfold ip; show sumN K (fun i => K.mul K.zero (g i)) n = K.zero
  induction n with
  | zero => rfl
  | succ n ih => show K.add (sumN K _ n) (K.mul K.zero (g n)) = K.zero; rw [ih]; lib_ring

include hz in
theorem ip_vsum_r (a : Nat) (m : Nat) : ∀ l2, ip K (fun i => x (i + a)) (vsum K x l2) (L + m)
    = l2.foldr (fun b acc2 => K.add (pr K x L a b) acc2) K.zero
  | [] => by rw [ip_comm]; exact ip_nil_l K x _ _
  | b :: l => by
    show ip K (fun i => x (i + a)) (fun i => K.add (x (i + b)) (vsum K x l i)) (L + m) = _
    rw [ip_add_r, ip_pair K x L hz a b m, ip_vsum_r a m l]; rfl

include hz in
theorem ip_vsum (m : Nat) (l2 : List Nat) : ∀ l1, ip K (vsum K x l1) (vsum K x l2) (L + m) = psum K x L l1 l2
  | [] => ip_nil_l K x _ _
  | a :: l => by
    show ip K (fun i => K.add (x (i + a)) (vsum K x l i)) (vsum K x l2) (L + m) = _
    rw [ip_add_l, ip_vsum_r K x L hz a m l2, ip_vsum m l2 l]; rfl

end AVs

#print axioms AVs.ip_pair
#print axioms AVs.ip_vsum

section test
variable {R : Type} (K : DetChain.CRing R) (x : Nat → R) (L : Nat)
example : AVs.psum K x L [1, 3] [0, 2] = K.add (K.add (AVs.pv K x L 0 1) (K.add (AVs.pv K x L 1 1) K.zero))
    (K.add (K.add (AVs.pv K x L 0 3) (K.add (AVs.pv K x L 2 1) K.zero)) K.zero) := rfl
end test
