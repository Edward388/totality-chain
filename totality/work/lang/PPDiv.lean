/-
  lang/PPDiv — T51 / G4 (b1) at all n, (pp1): **the convolution at a prime power runs over pairs of exponents**:
  for p = l + 2 prime and any f, g : ℕ → ℤ,
    pp_div   cv f g (p^e) = Σ_{(i, j) ∈ [0..e]²} [i + j = e] f(p^i) g(p^j)
  (lang/ConvMult.cv, dp).  The counting step key: [x₁x₂ = p^e] = Σ_{i, j} [i + j = e][x = (p^i, p^j)], from
    div_ppow   x₁x₂ = p^e ⇒ x₁ = p^i, x₂ = p^j, i + j = e   (lang/Val.split, split_uniq, ndv_mul)
    pow_inj    p^i = p^j ⇒ i = j.
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Val
import lang.ConvMult

namespace PPDiv

open FTAChain DetChain YMChain FiniteRecChain DivSplit ConvMult

local notation "Z" => LibInt.intR

theorem pow_add' (l i : Nat) : ∀ j, (l + 1 + 1) ^ i * (l + 1 + 1) ^ j = (l + 1 + 1) ^ (i + j)
  | 0 => nmul_one _
  | j + 1 => by
    show (l + 1 + 1) ^ i * ((l + 1 + 1) ^ j * (l + 1 + 1)) = (l + 1 + 1) ^ (i + j) * (l + 1 + 1)
    rw [← pow_add' l i j]
    lib_nat

theorem pow_inj (l i j : Nat) (h : (l + 1 + 1) ^ i = (l + 1 + 1) ^ j) : i = j :=
  Val.split_uniq l i j 1 1 (by rw [nmul_one, nmul_one]; exact h) (dv_one_absurd l) (dv_one_absurd l)

theorem eq1 : ∀ a b : Nat, a * b = 1 → a = 1
  | 0, b, h => Nat.noConfusion ((nzero_mul b).symm.trans h)
  | 1, _, _ => rfl
  | _ + 2, 0, h => Nat.noConfusion h
  | _ + 2, _ + 1, h => Nat.noConfusion (Nat.succ.inj h)

theorem pos_of_prod (a b n : Nat) (h : a * b = n) (hn : 1 ≤ n) : 1 ≤ a ∧ 1 ≤ b := by
  cases a with
  | zero => rw [← h, nzero_mul] at hn; exact absurd hn (Nat.not_succ_le_zero 0)
  | succ a' =>
    cases b with
    | zero => rw [← h] at hn; exact absurd hn (Nat.not_succ_le_zero 0)
    | succ b' => exact ⟨Nat.le_add_left 1 a', Nat.le_add_left 1 b'⟩

theorem le_mul_r (a b : Nat) (hb : 1 ≤ b) : a ≤ a * b := by
  obtain ⟨b', hb'⟩ := Cheb.le_dest2 1 b hb
  rw [← hb']
  exact Nat.le_add_left a (a * b')

theorem le_mul_l (a b : Nat) (ha : 1 ≤ a) : b ≤ a * b := by
  rw [nmul_comm]
  exact le_mul_r b a ha

theorem pow_pos (l : Nat) : ∀ v, 1 ≤ (l + 1 + 1) ^ v
  | 0 => Nat.le_refl 1
  | v + 1 => Nat.le_trans (pow_pos l v) (le_mul_r _ _ (Nat.le_add_left 1 (l + 1)))

theorem div_ppow (l e x1 x2 : Nat) (hp : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1)
    (h : x1 * x2 = (l + 1 + 1) ^ e) : ∃ i j, x1 = (l + 1 + 1) ^ i ∧ x2 = (l + 1 + 1) ^ j ∧ i + j = e := by
  obtain ⟨hx1, hx2⟩ := pos_of_prod x1 x2 _ h (pow_pos l e)
  obtain ⟨a, m1, h1, hm1⟩ := Val.split l x1 x1 (Nat.le_refl _) hx1
  obtain ⟨b, m2, h2, hm2⟩ := Val.split l x2 x2 (Nat.le_refl _) hx2
  have hab : (l + 1 + 1) ^ (a + b) * (m1 * m2) = (l + 1 + 1) ^ e * 1 := by
    rw [← pow_add' l a b, nmul_one, ← h, h1, h2]
    lib_nat
  have hs : a + b = e := Val.split_uniq l (a + b) e (m1 * m2) 1 hab (Val.ndv_mul l m1 m2 hp hm1 hm2) (dv_one_absurd l)
  rw [hs] at hab
  have hm : m1 * m2 = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos l e) hab
  have e1 : m1 = 1 := eq1 m1 m2 hm
  have e2 : m2 = 1 := eq1 m2 m1 ((nmul_comm m2 m1).trans hm)
  exact ⟨a, b, by rw [h1, e1, nmul_one], by rw [h2, e2, nmul_one], hs⟩

theorem key (l e : Nat) (hp : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) (x : Nat × Nat) :
    delta Z (x.1 * x.2) ((l + 1 + 1) ^ e)
      = sumK Z (fun ij => (Z).mul (delta Z (ij.1 + ij.2) e) (delta Z x ((l + 1 + 1) ^ ij.1, (l + 1 + 1) ^ ij.2))) (dp e) := by
  cases Nat.decEq (x.1 * x.2) ((l + 1 + 1) ^ e) with
  | isTrue h =>
    obtain ⟨i, j, hi, hj, hij⟩ := div_ppow l e x.1 x.2 hp h
    have pt : ∀ ij : Nat × Nat, (Z).mul (delta Z (ij.1 + ij.2) e) (delta Z x ((l + 1 + 1) ^ ij.1, (l + 1 + 1) ^ ij.2))
        = delta Z ij (i, j) := fun ij => by
      cases decEq ij (i, j) with
      | isTrue hq =>
        have s1 : ij.1 + ij.2 = e := by rw [hq]; exact hij
        have s2 : x = ((l + 1 + 1) ^ ij.1, (l + 1 + 1) ^ ij.2) := by rw [hq]; exact Prod.ext hi hj
        rw [dpos hq, dpos s1, dpos s2]
        lib_ring
      | isFalse hq =>
        have hx : ¬ x = ((l + 1 + 1) ^ ij.1, (l + 1 + 1) ^ ij.2) := fun e' => hq (by
          have a1 : (l + 1 + 1) ^ ij.1 = (l + 1 + 1) ^ i := (congrArg Prod.fst e').symm.trans hi
          have a2 : (l + 1 + 1) ^ ij.2 = (l + 1 + 1) ^ j := (congrArg Prod.snd e').symm.trans hj
          exact Prod.ext (pow_inj l _ _ a1) (pow_inj l _ _ a2))
        rw [dneg hq, dneg hx]
        lib_ring
    have bi : i ≤ e := by rw [← hij]; exact Nat.le_add_right i j
    have bj : j ≤ e := by rw [← hij]; exact Nat.le_add_left j i
    rw [dpos h, sumK_ext Z _ _ pt, count_dp (i, j) e bi bj]
  | isFalse h =>
    have pt : ∀ ij : Nat × Nat, (Z).mul (delta Z (ij.1 + ij.2) e) (delta Z x ((l + 1 + 1) ^ ij.1, (l + 1 + 1) ^ ij.2))
        = (Z).zero := fun ij => by
      cases Nat.decEq (ij.1 + ij.2) e with
      | isTrue hs =>
        have hx : ¬ x = ((l + 1 + 1) ^ ij.1, (l + 1 + 1) ^ ij.2) := fun e' => h (by
          rw [e']
          show (l + 1 + 1) ^ ij.1 * (l + 1 + 1) ^ ij.2 = (l + 1 + 1) ^ e
          rw [pow_add', hs])
        rw [dneg hx]
        lib_ring
      | isFalse hs =>
        rw [dneg hs]
        lib_ring
    rw [dneg h, sumK_ext Z _ _ pt, zsum]

theorem pp_div (f g : Nat → Int) (l e : Nat) (hp : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) :
    cv f g ((l + 1 + 1) ^ e)
      = sumK Z (fun ij => (Z).mul (delta Z (ij.1 + ij.2) e) ((Z).mul (f ((l + 1 + 1) ^ ij.1)) (g ((l + 1 + 1) ^ ij.2)))) (dp e) := by
  show sumK Z (fun x => (Z).mul (delta Z (x.1 * x.2) ((l + 1 + 1) ^ e)) ((Z).mul (f x.1) (g x.2))) (dp ((l + 1 + 1) ^ e)) = _
  have step : ∀ x : Nat × Nat, (Z).mul (delta Z (x.1 * x.2) ((l + 1 + 1) ^ e)) ((Z).mul (f x.1) (g x.2))
      = sumK Z (fun ij => (Z).mul ((Z).mul (delta Z (ij.1 + ij.2) e) (delta Z x ((l + 1 + 1) ^ ij.1, (l + 1 + 1) ^ ij.2)))
          ((Z).mul (f x.1) (g x.2))) (dp e) := fun x => by
    rw [key l e hp x, sumK_mul]
  rw [sumK_ext Z _ _ step, sumK_swap]
  apply sumK_ext
  intro ij
  cases Nat.decEq (ij.1 + ij.2) e with
  | isTrue hs =>
    have hP : (l + 1 + 1) ^ e = (l + 1 + 1) ^ ij.1 * (l + 1 + 1) ^ ij.2 := by rw [pow_add', hs]
    have b1 : ((l + 1 + 1) ^ ij.1, (l + 1 + 1) ^ ij.2).1 ≤ (l + 1 + 1) ^ e := by
      rw [hP]; exact le_mul_r _ _ (pow_pos l ij.2)
    have b2 : ((l + 1 + 1) ^ ij.1, (l + 1 + 1) ^ ij.2).2 ≤ (l + 1 + 1) ^ e := by
      rw [hP]; exact le_mul_l _ _ (pow_pos l ij.1)
    rw [dpos hs,
      sumK_ext Z (fun x => (Z).mul ((Z).mul (Z).one (delta Z x ((l + 1 + 1) ^ ij.1, (l + 1 + 1) ^ ij.2))) ((Z).mul (f x.1) (g x.2)))
        (fun x => (Z).mul (delta Z x ((l + 1 + 1) ^ ij.1, (l + 1 + 1) ^ ij.2)) ((Z).mul (f x.1) (g x.2)))
        (fun x => by lib_ring),
      pick_dp (fun x => (Z).mul (f x.1) (g x.2)) _ _ b1 b2]
    exact ((Z).one_mul _).symm
  | isFalse hs =>
    rw [dneg hs,
      sumK_ext Z (fun x => (Z).mul ((Z).mul (Z).zero (delta Z x ((l + 1 + 1) ^ ij.1, (l + 1 + 1) ^ ij.2))) ((Z).mul (f x.1) (g x.2)))
        (fun _ => (Z).zero) (fun x => by lib_ring), zsum]
    lib_ring

end PPDiv

#print axioms PPDiv.pow_add'
#print axioms PPDiv.pow_inj
#print axioms PPDiv.eq1
#print axioms PPDiv.pos_of_prod
#print axioms PPDiv.pow_pos
#print axioms PPDiv.div_ppow
#print axioms PPDiv.le_mul_r
#print axioms PPDiv.le_mul_l
#print axioms PPDiv.key
#print axioms PPDiv.pp_div
