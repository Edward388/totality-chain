/-
  lib/AmGmN.lean — T46 shared library (G1068): AM–GM for any number of nonnegative elements (division-free).

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0:
    G p q m          Σ_{k<m} (k+1) p^{m−1−k} q^k               (recursive)
    hb_id            p^{m+1} − (m+1) p q^m + m q^{m+1} = (p − q)² G p q m
    hbern            p, q ≥ 0 ⇒ (m+1) p q^m − m q^{m+1} ≤ p^{m+1}        (homogeneous Bernoulli)
    amgm_n           all x ≥ 0 ⇒ n^n Π x ≤ (Σ x)^n                         (n = length of the list)
  Step: S = Σ l, m = |l| ≥ 1, A = y + S; hbern for p = mA, q = (m+1)S gives m (m+1)^{m+1} S^m y ≤ m^{m+1} A^{m+1},
  combine with the induction hypothesis m^m Π ≤ S^m and cancel m^{m+1}. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebPow
import lib.NewtonK1
import lib.NewtonK2
import lib.LinCombZ

namespace LibAmGmN
open DetChain LibRing YMChain LibPascalLC LibChebPow LibNewtonK1 LibLCHeat

variable {R : Type} (K : CRing R)

def G (p q : R) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (K.mul p (G p q m)) (K.mul (K.add K.one (castN K m)) (pw K q m))

theorem hb_id (p q : R) : ∀ m,
    K.add (K.add (pw K p (m + 1)) (K.neg (K.mul (K.add K.one (castN K m)) (K.mul p (pw K q m))))) (K.mul (castN K m) (K.mul (pw K q m) q))
      = K.mul (K.mul (sub K p q) (sub K p q)) (G K p q m)
  | 0 => by
    show K.add (K.add (K.mul K.one p) (K.neg (K.mul (K.add K.one K.zero) (K.mul p K.one)))) (K.mul K.zero (K.mul K.one q))
      = K.mul (K.mul (sub K p q) (sub K p q)) K.zero
    lib_ring
  | m + 1 => by
    have ih := hb_id p q m
    show K.add (K.add (K.mul (pw K p (m + 1)) p) (K.neg (K.mul (K.add K.one (K.add K.one (castN K m))) (K.mul p (K.mul (pw K q m) q)))))
        (K.mul (K.add K.one (castN K m)) (K.mul (K.mul (pw K q m) q) q))
      = K.mul (K.mul (sub K p q) (sub K p q)) (K.add (K.mul p (G K p q m)) (K.mul (K.add K.one (castN K m)) (pw K q m)))
    lib_lcz K [ih] [p]

theorem pw_mul (a b : R) : ∀ m, pw K (K.mul a b) m = K.mul (pw K a m) (pw K b m)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | m + 1 => by show K.mul (pw K (K.mul a b) m) (K.mul a b) = K.mul (K.mul (pw K a m) a) (K.mul (pw K b m) b); rw [pw_mul a b m]; lib_ring

def prodL : List R → R
  | [] => K.one
  | x :: l => K.mul x (prodL l)

variable (O : ORing K)

theorem G_nonneg (p q : R) (hp : O.le K.zero p) (hq : O.le K.zero q) : ∀ m, O.le K.zero (G K p q m)
  | 0 => O.le_refl _
  | m + 1 => nn_add0 K O (O.mul_nonneg _ _ hp (G_nonneg p q hp hq m))
      (O.mul_nonneg _ _ (castN_nonneg K O (m + 1)) (pw_nonneg K O q hq m))

/-- **Homogeneous Bernoulli**: (m+1) p q^m − m q^{m+1} ≤ p^{m+1} for p, q ≥ 0. -/
theorem hbern (p q : R) (hp : O.le K.zero p) (hq : O.le K.zero q) (m : Nat) :
    O.le (K.add (K.mul (K.add K.one (castN K m)) (K.mul p (pw K q m))) (K.neg (K.mul (castN K m) (K.mul (pw K q m) q)))) (pw K p (m + 1)) := by
  have h := hb_id K p q m
  have g := O.mul_nonneg _ _ (LibNewtonK2.sq_nn K O (sub K p q)) (G_nonneg K O p q hp hq m)
  rw [← h] at g
  exact congr_le K O (by lib_ring) (by lib_ring)
    (O.add_le_add _ _ _ _ g (O.le_refl (K.add (K.mul (K.add K.one (castN K m)) (K.mul p (pw K q m))) (K.neg (K.mul (castN K m) (K.mul (pw K q m) q))))))

theorem prod_nonneg : ∀ l : List R, (∀ y, y ∈ l → O.le K.zero y) → O.le K.zero (prodL K l)
  | [], _ => zero_le_one K O
  | x :: l, h => O.mul_nonneg _ _ (h x (List.Mem.head _)) (prod_nonneg l (fun z hz => h z (List.Mem.tail _ hz)))

theorem s1_nn : ∀ l : List R, (∀ y, y ∈ l → O.le K.zero y) → O.le K.zero (s1 K l)
  | [], _ => O.le_refl _
  | x :: l, h => nn_add0 K O (h x (List.Mem.head _)) (s1_nn l (fun z hz => h z (List.Mem.tail _ hz)))

include O in
theorem pw_ne_zero (h10 : K.one ≠ K.zero) (t : R) (ht : O.le K.zero t) (h0 : t ≠ K.zero) : ∀ m, pw K t m ≠ K.zero
  | 0 => h10
  | m + 1 => fun e => h0 (O.pos_mul_eq_zero _ _ (pw_nonneg K O t ht m) (pw_ne_zero h10 t ht h0 m) e)

/-- **AM–GM**: n^n Π x ≤ (Σ x)^n for nonnegative entries (n = length). -/
theorem amgm_n (h10 : K.one ≠ K.zero) : ∀ l : List R, (∀ y, y ∈ l → O.le K.zero y) →
    O.le (K.mul (pw K (castN K l.length) l.length) (prodL K l)) (pw K (s1 K l) l.length)
  | [], _ => by
    show O.le (K.mul K.one K.one) K.one
    exact congr_le K O (show K.one = K.mul K.one K.one by lib_ring) rfl (O.le_refl K.one)
  | [y], _ => by
    show O.le (K.mul (K.mul K.one (K.add K.one K.zero)) (K.mul y K.one)) (K.mul K.one (K.add y K.zero))
    exact congr_le K O (by lib_ring) (by lib_ring) (O.le_refl y)
  | y :: z :: l', h => by
    have ih := amgm_n h10 (z :: l') (fun w hw => h w (List.Mem.tail _ hw))
    have hy := h y (List.Mem.head _)
    have hS := s1_nn K O (z :: l') (fun w hw => h w (List.Mem.tail _ hw))
    have hP := prod_nonneg K O (z :: l') (fun w hw => h w (List.Mem.tail _ hw))
    show O.le (K.mul (K.mul (pw K (K.add K.one (castN K (z :: l').length)) (z :: l').length) (K.add K.one (castN K (z :: l').length)))
        (K.mul y (prodL K (z :: l')))) (K.mul (pw K (K.add y (s1 K (z :: l'))) (z :: l').length) (K.add y (s1 K (z :: l'))))
    generalize hm : (z :: l').length = m at ih
    generalize s1 K (z :: l') = S at ih hS
    generalize prodL K (z :: l') = Pr at ih hP
    have hm1 : m = l'.length + 1 := hm.symm
    have hM : O.le K.zero (castN K m) := castN_nonneg K O m
    have hM0 : castN K m ≠ K.zero := by rw [hm1]; exact LibNewtonK2.castN_succ_ne_zero K O h10 l'.length
    have hM1 : O.le K.zero (K.add K.one (castN K m)) := castN_nonneg K O (m + 1)
    have hA : O.le K.zero (K.add y S) := nn_add0 K O hy hS
    -- homogeneous Bernoulli at p = M A, q = (1+M) S
    have hb := hbern K O (K.mul (castN K m) (K.add y S)) (K.mul (K.add K.one (castN K m)) S)
      (O.mul_nonneg _ _ hM hA) (O.mul_nonneg _ _ hM1 hS) m
    rw [pw_mul, pw_mul] at hb
    -- c · (M^m Π) ≤ c · S^m with c = M (1+M)^{m+1} y
    have hc : O.le K.zero (K.mul (K.mul (castN K m) (K.mul (pw K (K.add K.one (castN K m)) m) (K.add K.one (castN K m)))) y) :=
      O.mul_nonneg _ _ (O.mul_nonneg _ _ hM (O.mul_nonneg _ _ (pw_nonneg K O _ hM1 m) hM1)) hy
    have h1 := O.mul_le_mul_right _ _ _ ih hc
    have a1 : O.le (K.mul (K.mul (pw K (castN K m) m) (castN K m)) (K.mul (K.mul (pw K (K.add K.one (castN K m)) m) (K.add K.one (castN K m))) (K.mul y Pr)))
        (K.mul (pw K S m) (K.mul (K.mul (castN K m) (K.mul (pw K (K.add K.one (castN K m)) m) (K.add K.one (castN K m)))) y)) :=
      congr_le K O (by lib_ring) rfl h1
    have a2 : O.le (K.mul (pw K S m) (K.mul (K.mul (castN K m) (K.mul (pw K (K.add K.one (castN K m)) m) (K.add K.one (castN K m)))) y))
        (K.mul (K.mul (pw K (castN K m) m) (castN K m)) (K.mul (pw K (K.add y S) m) (K.add y S))) :=
      congr_le K O (by lib_ring) rfl hb
    have step := O.le_trans _ _ _ a1 a2
    have hMp : O.le K.zero (K.mul (pw K (castN K m) m) (castN K m)) := O.mul_nonneg _ _ (pw_nonneg K O _ hM m) hM
    have hMp0 : K.mul (pw K (castN K m) m) (castN K m) ≠ K.zero := pw_ne_zero K O h10 _ hM hM0 (m + 1)
    have step' : O.le (K.mul (K.mul (K.mul (pw K (K.add K.one (castN K m)) m) (K.add K.one (castN K m))) (K.mul y Pr)) (K.mul (pw K (castN K m) m) (castN K m)))
        (K.mul (K.mul (pw K (K.add y S) m) (K.add y S)) (K.mul (pw K (castN K m) m) (castN K m))) :=
      congr_le K O (by lib_ring) (by lib_ring) step
    have fin := O.pos_cancel _ _ _ hMp hMp0 step'
    show O.le (K.mul (K.mul (pw K (K.add K.one (castN K m)) m) (K.add K.one (castN K m))) (K.mul y Pr)) (K.mul (pw K (K.add y S) m) (K.add y S))
    exact fin

end LibAmGmN

#print axioms LibAmGmN.hb_id
#print axioms LibAmGmN.hbern
#print axioms LibAmGmN.amgm_n

#print axioms LibAmGmN.pw_mul
#print axioms LibAmGmN.G_nonneg
#print axioms LibAmGmN.prod_nonneg
#print axioms LibAmGmN.s1_nn
#print axioms LibAmGmN.pw_ne_zero
