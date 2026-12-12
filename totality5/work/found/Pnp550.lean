/-
  T330 piece 550. found/Pnp550 -- #SAT for layered circuits of constant depth with a number of
  leaf formulas linear in n, faster than exhaustive search by a factor exponential in n (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Theorem 1.1, with weaker constants).

  Concrete parameters c = 64 k + 1, L n = floor(n / c), D n = n - L n meet the conditions of
  Pnp549.GdE at all calls once c^(t+1) <= n (gdE_of). With E = 2^(k+1), 1 + d = 2^(k+2) and every m
  with c^(t+1) ((k+2) m) <= n,
      workR * (d+1)^m * E^(M (t+1)) <= 2^(t+1) * 2^n * (d^m + d^m) * (1 + E)^(M (t+1))  (linear_exp),
  for a layered circuit of depth t + 1 with leaf terms of width at most k on n variables and at most
  M leaf formulas; Pnp541.cntR_count gives the exact count. So the visited leaves are at most
  2^(t+2) 2^n (1 - 2^-(k+2))^m (1 + 2^-(k+1))^(M (t+1)), below 2^n by a factor exponential in n
  when M (t+1) < m / 4, that is M linear in n with a small constant.
    * a10, cndE_of, gdE_of, wbE_eq, k1, k2, k3, k4, work_expE, k5, k6, linear_exp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp549
import lib.Semi

namespace Found.Pnp550

open Found.RootComp (CNF)
open Found.Pnp9 (pow2)
open Found.Pnp333 (Bk)
open Found.Pnp334 (pow2_pos)
open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp469 (Ok)
open Found.Pnp527 (selS sel0)
open Found.Pnp528 (pow2_add' Li)
open Found.Pnp529 (pow2_eq')
open Found.Pnp533 (wbP)
open Found.Pnp534 (b0 b1)
open Found.Pnp535 (dv dv_le dm_spec dv_ge)
open Found.Pnp536 (Dc ld_sum pow_step c_le_pow one_le_pow')
open Found.Pnp537 (li_ge)
open Found.Pnp538 (a9)
open Found.Pnp542 (InvR workR)
open Found.Pnp544 (pow_addM pow_mono_base le_dest bk_exp)
open Found.Pnp549 (CndE GdE work_leE)

theorem a10 (k l : Nat) : (64 * k + 1) * l = l + 2 * (2 * (16 * k * l)) := by lib_nat

theorem cndE_of (c k n : Nat) (hk : 1 <= k) (hc : 64 * k + 1 <= c) (hn : c <= n) : CndE k (dv c) (Dc c) n := by
  have hc1 : 1 <= c := Nat.le_trans (Nat.le_add_left 1 _) hc
  have hs := ld_sum c hc1 n
  have h1 : 1 <= dv c n := dv_ge c hc1 n 1 (by rw [Nat.mul_one]; exact hn)
  refine ⟨hs, Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_left 1 15) hk) h1, ?_⟩
  have hcl : (64 * k + 1) * dv c n <= n := Nat.le_trans (Nat.mul_le_mul_right _ hc) (dv_le c hc1 n)
  rw [a10] at hcl
  have h3 : dv c n + 2 * (2 * (16 * k * dv c n)) <= dv c n + Dc c n := by rw [hs]; exact hcl
  exact Found.Owf3.add_cancel_le _ _ _ h3

theorem gdE_of (c k : Nat) (hk : 1 <= k) (hc : 64 * k + 1 <= c) :
    forall (t n : Nat), c ^ (t + 1) <= n -> GdE k (dv c) (Dc c) t n
  | 0, n, hn => cndE_of c k n hk hc (Nat.le_trans (c_le_pow c (Nat.le_trans (Nat.le_add_left 1 _) hc) 0) hn)
  | t + 1, n, hn => by
    have hc1 : 1 <= c := Nat.le_trans (Nat.le_add_left 1 _) hc
    exact ⟨cndE_of c k n hk hc (Nat.le_trans (c_le_pow c hc1 (t + 1)) hn),
      gdE_of c k hk hc t (dv c n) (pow_step c (t + 1) n hc1 hn)⟩

theorem wbE_eq (k : Nat) (L D : Nat -> Nat) : forall (t n : Nat), GdE k L D t n ->
    wbP k L D t n * 2 ^ (Li L t n) = 2 ^ (t + 1) * 2 ^ n * (Bk k (Li L t n) + Bk k (Li L t n))
  | 0, n, hg => by
    have hc : CndE k L D n := hg
    have e := pow2_add' (L n) (D n)
    rw [hc.1] at e
    show 2 * 2 ^ (D n) * (Bk k (L n) + Bk k (L n)) * 2 ^ (L n) = 2 * 2 ^ n * (Bk k (L n) + Bk k (L n))
    rw [e]
    exact b0 _ _ _
  | t + 1, n, hg => by
    have hc : CndE k L D n /\ GdE k L D t (L n) := hg
    have e := pow2_add' (L n) (D n)
    rw [hc.1.1] at e
    show 2 * 2 ^ (D n) * wbP k L D t (L n) * 2 ^ (Li L t (L n)) =
      2 ^ (t + 1) * 2 * 2 ^ n * (Bk k (Li L t (L n)) + Bk k (Li L t (L n)))
    rw [Found.Owf10.mul_assoc' (2 * 2 ^ (D n)), wbE_eq k L D t (L n) hc.2, e]
    exact b1 _ _ _ _

theorem k1 (W A Q T : Nat) : W * A * Q * T = W * A * (Q * T) := by lib_nat
theorem k2 (P R Q T : Nat) : P * R * (Q * T) = P * T * (Q * R) := by lib_nat
theorem k3 (G B Y R : Nat) : G * (B + B) * (Y * R) = G * (B * Y + B * Y) * R := by lib_nat
theorem k4 (G X T R : Nat) : G * (X * T + X * T) * R = G * (X + X) * R * T := by lib_nat

theorem work_expE (k : Nat) (hk : 1 <= k) (L D : Nat -> Nat) (t : Nat) (b : Bool) (f : LC) (R : CNF)
    (n M : Nat) (hI : InvR k t b f R n M) (hg : GdE k L D t n) (q r d : Nat) (hd : 1 + d = pow2 (k + 2))
    (hl : Li L t n = r + q * (k + 2)) :
    workR k D (selS k L D) (sel0 k L D) t b f R n * (2 ^ (k + 1)) ^ (M * (t + 1)) * (d + 1) ^ q <=
      2 ^ (t + 1) * 2 ^ n * (d ^ q + d ^ q) * (1 + 2 ^ (k + 1)) ^ (M * (t + 1)) := by
  have hw := work_leE k hk L D t b f R n M hI hg
  have he := wbE_eq k L D t n hg
  have hb := bk_exp k q r d hd
  rw [<- hl] at hb
  have h1 := Nat.mul_le_mul_right ((d + 1) ^ q * 2 ^ (Li L t n)) hw
  rw [<- k1, k2, he, k3] at h1
  have h2 := Nat.le_trans h1 (Nat.mul_le_mul_right ((1 + 2 ^ (k + 1)) ^ (M * (t + 1)))
    (Nat.mul_le_mul_left (2 ^ (t + 1) * 2 ^ n) (Nat.add_le_add hb hb)))
  rw [k4] at h2
  have hpos : 1 <= 2 ^ (Li L t n) := by rw [<- pow2_eq']; exact pow2_pos _
  exact Found.Pnp101.cancel_r hpos h2

theorem k5 (W A Y Z : Nat) : W * A * (Y * Z) = W * A * Y * Z := by lib_nat
theorem k6 (G X V R : Nat) : G * (X * V + X * V) * R = G * (X + X) * R * V := by lib_nat

/-- Linear number of leaf formulas: savings exponential in n. -/
theorem linear_exp (k : Nat) (hk : 1 <= k) (t : Nat) (b : Bool) (f : LC) (n M : Nat) (hl : Lay (t + 1) b f)
    (hO : AllT (Ok n k) f) (hM : (lvD f).length <= M) (d : Nat) (hd : 1 + d = pow2 (k + 2)) (m : Nat)
    (hc : (64 * k + 1) ^ (t + 1) <= n) (hn : (64 * k + 1) ^ (t + 1) * ((k + 2) * m) <= n) :
    workR k (Dc (64 * k + 1)) (selS k (dv (64 * k + 1)) (Dc (64 * k + 1)))
        (sel0 k (dv (64 * k + 1)) (Dc (64 * k + 1))) t b f [] n * (2 ^ (k + 1)) ^ (M * (t + 1)) * (d + 1) ^ m <=
      2 ^ (t + 1) * 2 ^ n * (d ^ m + d ^ m) * (1 + 2 ^ (k + 1)) ^ (M * (t + 1)) := by
  have hc1 : 1 <= 64 * k + 1 := Nat.le_add_left 1 _
  have hk2 : 1 <= k + 2 := Nat.le_add_left 1 (k + 1)
  have hg := gdE_of (64 * k + 1) k hk (Nat.le_refl _) t n hc
  have hli := li_ge (64 * k + 1) hc1 t n _ hn
  have hs := dm_spec (k + 2) hk2 (Li (dv (64 * k + 1)) t n)
  have hq : m <= dv (k + 2) (Li (dv (64 * k + 1)) t n) := dv_ge (k + 2) hk2 _ _ hli
  have hR : forall c, c ∈ ([] : CNF) -> Found.Pnp328.VB n c := fun _ h => nomatch h
  have hw := work_expE k hk _ _ t b f [] n M ⟨hl, hO, hM, hR, fun _ h => nomatch h⟩ hg
    _ _ d hd (hs.1.trans (a9 (k + 2) _ _))
  obtain ⟨j, ej⟩ := le_dest hq
  have ej2 : (Found.Pnp535.dm (k + 2) (Li (dv (64 * k + 1)) t n)).1 = m + j := ej.symm
  rw [ej2, pow_addM (d + 1) m j, pow_addM d m j, k5, k6] at hw
  have h2 := Nat.le_trans hw
    (Nat.mul_le_mul (Nat.le_refl _) (pow_mono_base d (d + 1) (Nat.le_succ d) j))
  have hpos : 1 <= (d + 1) ^ j := one_le_pow' (d + 1) (Nat.le_add_left 1 d) j
  exact Found.Pnp101.cancel_r hpos h2

end Found.Pnp550

#print axioms Found.Pnp550.a10
#print axioms Found.Pnp550.cndE_of
#print axioms Found.Pnp550.gdE_of
#print axioms Found.Pnp550.wbE_eq
#print axioms Found.Pnp550.k1
#print axioms Found.Pnp550.k2
#print axioms Found.Pnp550.k3
#print axioms Found.Pnp550.k4
#print axioms Found.Pnp550.work_expE
#print axioms Found.Pnp550.k5
#print axioms Found.Pnp550.k6
#print axioms Found.Pnp550.linear_exp
