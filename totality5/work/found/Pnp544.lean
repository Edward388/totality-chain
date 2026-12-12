/-
  T330 piece 544. found/Pnp544 -- the savings of the counting algorithm grow with n (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Theorem 1.1 in the form
  2^n * (d / (d+1))^(n / K) with K depending on the depth, the width and the number of leaves).

  Under the invariant and the conditions along the calls (Pnp542), if the last level has
  l = r + q (k+2) stars and 1 + d = 2^(k+2), then
      workR * (d+1)^q <= 2^(t+1) * 2^n * (d^q + d^q)                               (work_exp),
  from Pnp334.B_iter. For the concrete parameters of Pnp543 (c = 32 (M+1) k + 1), every m with
  c^(t+1) ((k+2) m) <= n and c^(t+1) <= n gives
      workR * (d+1)^m <= 2^(t+1) * 2^n * (d^m + d^m)                               (depth_exp),
  so the number of visited leaves is at most 2^(t+2) 2^n (1 - 2^-(k+2))^m with m about
  n / (c^(t+1) (k+2)).
    * pow_addM, pow_mono_base, le_dest, f0, bk_exp, f1, f2, f3, work_exp, f4, depth_exp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp543
import lib.Semi

namespace Found.Pnp544

open Found.RootComp (CNF)
open Found.Pnp9 (pow2)
open Found.Pnp333 (Bk)
open Found.Pnp334 (pow2_pos B_iter B_base)
open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp469 (Ok)
open Found.Pnp527 (selS sel0)
open Found.Pnp528 (pow2_add' Li)
open Found.Pnp529 (pow2_eq' pow_mul2)
open Found.Pnp533 (wbP)
open Found.Pnp535 (dv dm_spec dv_ge)
open Found.Pnp536 (Dc one_le_pow')
open Found.Pnp537 (li_ge)
open Found.Pnp538 (a9)
open Found.Pnp542 (InvR GdR workR work_leR)
open Found.Pnp543 (wbR_eq gdR_of)

theorem pow_addM (a m : Nat) : forall j : Nat, a ^ (m + j) = a ^ m * a ^ j
  | 0 => (Nat.mul_one _).symm
  | j + 1 => by
    show a ^ (m + j) * a = a ^ m * (a ^ j * a)
    rw [pow_addM a m j]
    exact Found.Owf10.mul_assoc' _ _ _

theorem pow_mono_base (a b : Nat) (h : a <= b) : forall j : Nat, a ^ j <= b ^ j
  | 0 => Nat.le_refl 1
  | j + 1 => Nat.mul_le_mul (pow_mono_base a b h j) h

theorem le_dest {m : Nat} : forall {q : Nat}, m <= q -> Exists fun j => m + j = q
  | _, Nat.le.refl => ⟨0, rfl⟩
  | _, Nat.le.step h => match le_dest h with
    | ⟨j, e⟩ => ⟨j + 1, congrArg Nat.succ e⟩

theorem f0 (x y z : Nat) : x * y * z = x * (y * z) := by lib_nat

theorem bk_exp (k q r d : Nat) (hd : 1 + d = pow2 (k + 2)) :
    Bk k (r + q * (k + 2)) * (d + 1) ^ q <= d ^ q * 2 ^ (r + q * (k + 2)) := by
  have h1 : Bk k (r + q * (k + 2)) <= d ^ q * 2 ^ r :=
    Nat.le_trans (B_iter k r d hd q) (Nat.mul_le_mul (Nat.le_refl _) (by rw [<- pow2_eq']; exact B_base k r))
  have e : (d + 1) ^ q = 2 ^ (q * (k + 2)) := by rw [Nat.add_comm d 1, hd, pow2_eq', pow_mul2]
  rw [e, pow2_add' r]
  exact Nat.le_trans (Nat.mul_le_mul h1 (Nat.le_refl _)) (Nat.le_of_eq (f0 _ _ _))

theorem f1 (W Q T : Nat) : W * Q * T = W * T * Q := by lib_nat
theorem f2 (G B Q : Nat) : G * (B + B) * Q = G * (B * Q + B * Q) := by lib_nat
theorem f3 (G X T : Nat) : G * (X * T + X * T) = G * (X + X) * T := by lib_nat

/-- The work shrinks by the factor (d / (d+1))^q. -/
theorem work_exp (k : Nat) (hk : 1 <= k) (L D : Nat -> Nat) (t : Nat) (b : Bool) (f : LC) (R : CNF)
    (n M : Nat) (hI : InvR k t b f R n M) (hg : GdR k L D t n M) (q r d : Nat) (hd : 1 + d = pow2 (k + 2))
    (hl : Li L t n = r + q * (k + 2)) :
    workR k D (selS k L D) (sel0 k L D) t b f R n * (d + 1) ^ q <= 2 ^ (t + 1) * 2 ^ n * (d ^ q + d ^ q) := by
  have hw := work_leR k hk L D t b f R n M hI hg
  have he := wbR_eq k L D t n M hg
  have hb := bk_exp k q r d hd
  rw [<- hl] at hb
  have h1 : workR k D (selS k L D) (sel0 k L D) t b f R n * (d + 1) ^ q * 2 ^ (Li L t n) <=
      wbP k L D t n * 2 ^ (Li L t n) * (d + 1) ^ q := by
    rw [f1]
    exact Nat.mul_le_mul (Nat.mul_le_mul hw (Nat.le_refl _)) (Nat.le_refl _)
  rw [he, f2] at h1
  have h2 := Nat.le_trans h1 (Nat.mul_le_mul (Nat.le_refl (2 ^ (t + 1) * 2 ^ n)) (Nat.add_le_add hb hb))
  rw [f3] at h2
  have hpos : 1 <= 2 ^ (Li L t n) := by rw [<- pow2_eq']; exact pow2_pos _
  exact Found.Pnp101.cancel_r hpos h2

theorem f4 (W Qm Qj G Xm Xj : Nat) (h : W * (Qm * Qj) <= G * (Xm * Xj + Xm * Xj)) :
    W * Qm * Qj <= G * (Xm + Xm) * Xj := by
  have e1 : W * Qm * Qj = W * (Qm * Qj) := by lib_nat
  have e2 : G * (Xm * Xj + Xm * Xj) = G * (Xm + Xm) * Xj := by lib_nat
  rw [e1, <- e2]
  exact h

/-- Concrete parameters: the savings grow linearly in n in the exponent. -/
theorem depth_exp (k : Nat) (hk : 1 <= k) (t : Nat) (b : Bool) (f : LC) (n M : Nat) (hl : Lay (t + 1) b f)
    (hO : AllT (Ok n k) f) (hM : (lvD f).length <= M) (d : Nat) (hd : 1 + d = pow2 (k + 2)) (m : Nat)
    (hc : (32 * (M + 1) * k + 1) ^ (t + 1) <= n)
    (hn : (32 * (M + 1) * k + 1) ^ (t + 1) * ((k + 2) * m) <= n) :
    workR k (Dc (32 * (M + 1) * k + 1)) (selS k (dv (32 * (M + 1) * k + 1)) (Dc (32 * (M + 1) * k + 1)))
        (sel0 k (dv (32 * (M + 1) * k + 1)) (Dc (32 * (M + 1) * k + 1))) t b f [] n * (d + 1) ^ m <=
      2 ^ (t + 1) * 2 ^ n * (d ^ m + d ^ m) := by
  have hc1 : 1 <= 32 * (M + 1) * k + 1 := Nat.le_add_left 1 _
  have hk2 : 1 <= k + 2 := Nat.le_add_left 1 (k + 1)
  have hg := gdR_of (32 * (M + 1) * k + 1) k M hk (Nat.le_refl _) t n hc
  have hli := li_ge (32 * (M + 1) * k + 1) hc1 t n _ hn
  have hs := dm_spec (k + 2) hk2 (Li (dv (32 * (M + 1) * k + 1)) t n)
  have hq : m <= dv (k + 2) (Li (dv (32 * (M + 1) * k + 1)) t n) := dv_ge (k + 2) hk2 _ _ hli
  have hR : forall c, c ∈ ([] : CNF) -> Found.Pnp328.VB n c := fun _ h => nomatch h
  have hw := work_exp k hk _ _ t b f [] n M ⟨hl, hO, hM, hR, fun _ h => nomatch h⟩ hg
    _ _ d hd (hs.1.trans (a9 (k + 2) _ _))
  obtain ⟨j, ej⟩ := le_dest hq
  have ej2 : (Found.Pnp535.dm (k + 2) (Li (dv (32 * (M + 1) * k + 1)) t n)).1 = m + j := ej.symm
  rw [ej2, pow_addM (d + 1) m j, pow_addM d m j] at hw
  have h2 := Nat.le_trans (f4 _ _ _ _ _ _ hw)
    (Nat.mul_le_mul (Nat.le_refl _) (pow_mono_base d (d + 1) (Nat.le_succ d) j))
  have hpos : 1 <= (d + 1) ^ j := one_le_pow' (d + 1) (Nat.le_add_left 1 d) j
  exact Found.Pnp101.cancel_r hpos h2

end Found.Pnp544

#print axioms Found.Pnp544.pow_addM
#print axioms Found.Pnp544.pow_mono_base
#print axioms Found.Pnp544.le_dest
#print axioms Found.Pnp544.f0
#print axioms Found.Pnp544.bk_exp
#print axioms Found.Pnp544.f1
#print axioms Found.Pnp544.f2
#print axioms Found.Pnp544.f3
#print axioms Found.Pnp544.work_exp
#print axioms Found.Pnp544.f4
#print axioms Found.Pnp544.depth_exp
