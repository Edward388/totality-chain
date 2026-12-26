/-
  lib/acc/AccPeel.lean — T46 shared library, P vs NP cell 5' (round 749). **Peeling the largest gate: an n^(3/2) wire
  bound.** Setting the inputs of a gate set S0 to 0 turns a circuit computing the second count bit on a domain A into
  one computing it on A minus S0 (dom_shrink), and the wires inside S0 are lost (cnt_split0). Repeatedly peeling the
  largest non-affine gate (after cutting the sets to A and merging equal sets) while its size exceeds t + 5, and using
  the pair bound otherwise, gives for every split a = b + e of the domain size and every t >= 4:
  e * t <= 3 W or b * b <= b + (t + 5) W (peel), W the wires into A. For the whole input (wires32): with b = e = n / 2
  and t about sqrt n this is W >= c * n^(3/2) for XORs of MOD_6 count gates computing the second count bit.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDomTop
namespace LibAccPeel
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashAvg (gsum_le)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS cntS_all)
open LibAccMod3Gates (sz)
open LibAccSubPeriod (Fm affine)
open LibAccGateMerge (merge gF mx mx_ge mx_att xsF_congr)
open LibAccDomCancel (DomC)
open LibAccDomPair (pairs_boundA)
open LibAccDomTop (top_boundA sz_and)

theorem cntS_congr_y (P Q y : Nat → Bool) : ∀ n, (∀ j, j < n → (P j && y j) = (Q j && y j)) →
    cntS P y n = cntS Q y n
  | 0, _ => rfl
  | n + 1, h => by
    show cntS P y n + cond (P n && y n) 1 0 = cntS Q y n + cond (Q n && y n) 1 0
    rw [cntS_congr_y P Q y n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem dom_cut (n r : Nat) (A : Nat → Bool) (S F : Nat → Nat → Bool) (hC : DomC n r A S F) :
    DomC n r A (fun g j => S g j && A j) F := by
  intro y hy
  rw [← hC y hy]
  exact xsF_congr _ _ y r (fun g _ => by
    show F g (cntS (fun j => S g j && A j) y n) = F g (cntS (S g) y n)
    rw [cntS_congr_y (fun j => S g j && A j) (S g) y n (fun j _ => by
      show ((S g j && A j) && y j) = (S g j && y j)
      cases a : A j
      · rw [hy j a]; cases S g j <;> rfl
      · cases S g j <;> rfl)])

theorem dom_shrink (n r : Nat) (A A' : Nat → Bool) (S F : Nat → Nat → Bool) (hC : DomC n r A S F)
    (hsub : ∀ j, A' j = true → A j = true) : DomC n r A' S F := by
  intro y hy
  have hy2 : ∀ j, A j = false → y j = false := by
    intro j hj
    cases a : A' j
    · exact hy j a
    · rw [hsub j a] at hj; exact Bool.noConfusion hj
  rw [hC y hy2, cntS_congr_y A A' y n (fun j _ => by
    cases a : A' j
    · rw [hy j a]; cases A j <;> rfl
    · rw [hsub j a])]

theorem cnt_le_sz (A Q : Nat → Bool) : ∀ n, cntS A Q n ≤ sz Q n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show cntS A Q n + cond (A n && Q n) 1 0 ≤ sz Q n + cond (Q n && true) 1 0
    exact Nat.add_le_add (cnt_le_sz A Q n) (by cases A n <;> cases Q n <;> decide)

theorem cnt_comm (P Q : Nat → Bool) : ∀ n, cntS P Q n = cntS Q P n
  | 0 => rfl
  | n + 1 => by
    show cntS P Q n + cond (P n && Q n) 1 0 = cntS Q P n + cond (Q n && P n) 1 0
    rw [cnt_comm P Q n]; cases P n <;> cases Q n <;> rfl

theorem gsum_add2 (f g : Nat → Nat) : ∀ r, gsum (fun i => f i + g i) r = gsum f r + gsum g r
  | 0 => rfl
  | r + 1 => by
    show gsum (fun i => f i + g i) r + (f r + g r) = (gsum f r + f r) + (gsum g r + g r)
    rw [gsum_add2 f g r]
    generalize gsum f r = x
    generalize gsum g r = y
    generalize f r = a
    generalize g r = b
    lib_nat

theorem cnt_split0 (A S0 Q : Nat → Bool) : ∀ n, (∀ j, j < n → S0 j = true → A j = true) →
    cntS A Q n = cntS (fun j => A j && !S0 j) Q n + cntS S0 Q n
  | 0, _ => rfl
  | n + 1, h => by
    show cntS A Q n + cond (A n && Q n) 1 0
      = (cntS (fun j => A j && !S0 j) Q n + cond ((A n && !S0 n) && Q n) 1 0) + (cntS S0 Q n + cond (S0 n && Q n) 1 0)
    rw [cnt_split0 A S0 Q n (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    have e : cond (A n && Q n) 1 0 = cond ((A n && !S0 n) && Q n) 1 0 + cond (S0 n && Q n) 1 0 := by
      cases s : S0 n
      · cases A n <;> cases Q n <;> rfl
      · rw [h n (Nat.lt_succ_self n) s]; cases Q n <;> rfl
    rw [e]
    generalize cntS (fun j => A j && !S0 j) Q n = x
    generalize cntS S0 Q n = z
    generalize cond ((A n && !S0 n) && Q n) 1 0 = p
    generalize cond (S0 n && Q n) 1 0 = q
    lib_nat

theorem add_le_cancel (a b : Nat) : ∀ k, a + k ≤ b + k → a ≤ b
  | 0, h => h
  | k + 1, h => add_le_cancel a b k (Nat.le_of_succ_le_succ h)

theorem sq_mono (b e X : Nat) (h : (b + e) * (b + e) ≤ (b + e) + X) : b * b ≤ b + X := by
  cases e with
  | zero => exact h
  | succ e =>
    have ex : (b + (e + 1)) * (b + (e + 1)) = b * b + (e + 1) + (e + 1) * (2 * b + e) := by lib_nat
    rw [ex] at h
    have h2 : b * b + (e + 1) ≤ b + (e + 1) + X := Nat.le_trans (Nat.le_add_right _ _) h
    have ex2 : b + (e + 1) + X = b + X + (e + 1) := by lib_nat
    rw [ex2] at h2
    exact add_le_cancel _ _ (e + 1) h2

/-- The top-degree wires beat m * t when m > t + 5. -/
theorem mt_le (m t d I : Nat) (big : t + 5 < m) (hd : m ≤ d + 3) (hI : LibMod.dv 3 m * d ≤ I) : m * t ≤ 3 * I := by
  obtain ⟨u, hu⟩ := Nat.le.dest big
  have hm : m = t + 6 + u := hu.symm
  have s := LibMod.spec 3 m
  have ml : LibMod.md 3 m < 3 := LibMod.md_lt (by decide : 0 < 3) m
  generalize LibMod.dv 3 m = q at hI s
  generalize LibMod.md 3 m = rr at s ml
  have q3 : t + 4 + u ≤ 3 * q := by
    have a : t + 4 + u + 2 ≤ 3 * q + 2 := by
      have a1 : m ≤ 3 * q + 2 := by rw [s]; exact Nat.add_le_add_left (Nat.le_of_lt_succ ml) _
      have a2 : t + 4 + u + 2 = m := by rw [hm]; lib_nat
      rw [a2]; exact a1
    exact Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ a)
  have d3 : t + 3 + u ≤ d := by
    have a : t + 3 + u + 3 ≤ d + 3 := by
      have a2 : t + 3 + u + 3 = m := by rw [hm]; lib_nat
      rw [a2]; exact hd
    exact Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ a))
  have p := Nat.mul_le_mul q3 d3
  have ex : (t + 4 + u) * (t + 3 + u) = (t + 6 + u) * t + (t + 12 + u * (t + 7) + u * u) := by lib_nat
  have ex2 : 3 * q * d = 3 * (q * d) := by lib_nat
  rw [ex, ex2] at p
  rw [hm]
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) p) (Nat.mul_le_mul_left 3 hI)

/-- **One peeling step.** -/
theorem peel_step (n t : Nat) (ht : 4 ≤ t) (a b e : Nat) (A : Nat → Bool) (r : Nat) (S : Nat → Nat → Bool)
    (fm : Nat → Nat) (hab : a = b + e) (hA : sz A n = a) (hfm : ∀ g, g < r → fm g < 64)
    (hC : DomC n r A S (fun g => Fm (fm g)))
    (IH : ∀ (a' b' e' : Nat) (A' : Nat → Bool) (r' : Nat) (S' : Nat → Nat → Bool) (fm' : Nat → Nat),
      a' < a → a' = b' + e' → sz A' n = a' → (∀ g, g < r' → fm' g < 64) → DomC n r' A' S' (fun g => Fm (fm' g)) →
      e' * t ≤ 3 * gsum (fun g => cntS A' (S' g) n) r' ∨ b' * b' ≤ b' + (t + 5) * gsum (fun g => cntS A' (S' g) n) r') :
    e * t ≤ 3 * gsum (fun g => cntS A (S g) n) r ∨ b * b ≤ b + (t + 5) * gsum (fun g => cntS A (S g) n) r := by
  have hCT : DomC n r A (fun g j => S g j && A j) (fun g => Fm (fm g)) := dom_cut n r A S _ hC
  obtain ⟨r', S', fm', h1, h2, h3, h4, h5⟩ := merge n (fun g j => S g j && A j) fm r hfm
  have hC' : DomC n r' A S' (fun g => Fm (fm' g)) := fun y hy => Eq.trans (h1 y) (hCT y hy)
  have hW : gsum (fun g => cntS A (S' g) n) r' ≤ gsum (fun g => cntS A (S g) n) r := by
    refine Nat.le_trans (gsum_le _ _ r' (fun g _ => cnt_le_sz A (S' g) n)) (Nat.le_trans h2 (Nat.le_of_eq ?_))
    exact gsum_congr _ _ r (fun g _ => Eq.trans (sz_and (S g) A n) (cnt_comm (S g) A n))
  have inA : ∀ g, g < r' → affine (fm' g) = false → ∀ j, j < n → S' g j = true → A j = true := by
    intro g hg ha j hj hs
    obtain ⟨h, _, _, sh⟩ := h5 g hg ha
    have t2 : (S h j && A j) = true := Eq.trans (sh j hj).symm hs
    cases a : A j
    · rw [a, Bool.and_false] at t2; exact Bool.noConfusion t2
    · rfl
  let v : Nat → Nat := fun g => cond (affine (fm' g)) 0 (sz (S' g) n)
  have hszm : ∀ g, g < r' → affine (fm' g) = false → sz (S' g) n ≤ mx v r' := fun g hg ha => by
    have a := mx_ge v r' g hg
    have b : v g = sz (S' g) n := by show cond (affine (fm' g)) 0 (sz (S' g) n) = _; rw [ha]; rfl
    rw [b] at a; exact a
  cases Nat.lt_or_ge (t + 5) (mx v r') with
  | inr small =>
    right
    have pb := pairs_boundA n r' (t + 5) A S' fm' hC'
      (fun g hg ha => Nat.le_trans (cnt_le_sz A (S' g) n) (Nat.le_trans (hszm g hg ha) small))
    rw [hA, hab] at pb
    exact sq_mono b e _ (Nat.le_trans pb (Nat.add_le_add_left (Nat.mul_le_mul_left _ hW) _))
  | inl big =>
    have h9 : 9 ≤ mx v r' := Nat.le_trans (Nat.add_le_add_right ht 5) (Nat.le_of_lt big)
    obtain ⟨g0, hg0, e0⟩ := mx_att v r' (Nat.lt_of_lt_of_le (by decide : 0 < 9) h9)
    cases a0 : affine (fm' g0)
    · have hm0 : sz (S' g0) n = mx v r' := by
        rw [← e0]; show sz (S' g0) n = cond (affine (fm' g0)) 0 (sz (S' g0) n); rw [a0]; rfl
      generalize mx v r' = m at hm0 h9 big hszm
      have hS0A := inA g0 hg0 a0
      obtain ⟨d, hd1, hd2⟩ := top_boundA n r' m g0 A S' fm' hC' h4 hszm h3 hg0 a0 hm0 h9 hS0A
      have mt := mt_le m t d _ big hd1 hd2
      have hC'' : DomC n r' (fun j => A j && !S' g0 j) S' (fun g => Fm (fm' g)) :=
        dom_shrink n r' A _ S' _ hC' (fun j h => by
          cases a : A j
          · have h' : (A j && !S' g0 j) = true := h
            rw [a] at h'; exact Bool.noConfusion h'
          · rfl)
      have sA : a = sz (fun j => A j && !S' g0 j) n + m := by
        rw [← hA, ← hm0]; exact cnt_split0 A (S' g0) (fun _ => true) n hS0A
      have sW : gsum (fun g => cntS A (S' g) n) r'
          = gsum (fun g => cntS (fun j => A j && !S' g0 j) (S' g) n) r' + gsum (fun g => cntS (S' g0) (S' g) n) r' := by
        rw [← gsum_add2]; exact gsum_congr _ _ r' (fun g _ => cnt_split0 A (S' g0) (S' g) n hS0A)
      have IW : gsum (fun g => cntS (S' g0) (S' g) n) r' ≤ gsum (fun g => cntS A (S g) n) r :=
        Nat.le_trans (by rw [sW]; exact Nat.le_add_left _ _) hW
      have RW : gsum (fun g => cntS (fun j => A j && !S' g0 j) (S' g) n) r' ≤ gsum (fun g => cntS A (S g) n) r :=
        Nat.le_trans (by rw [sW]; exact Nat.le_add_right _ _) hW
      generalize ha' : sz (fun j => A j && !S' g0 j) n = a' at sA
      cases Nat.lt_or_ge a' b with
      | inl lt =>
        left
        have em : e ≤ m := by
          cases Nat.lt_or_ge m e with
          | inr ge => exact ge
          | inl lt2 =>
            have c := Nat.add_lt_add lt lt2
            rw [← sA, ← hab] at c
            exact absurd c (Nat.lt_irrefl a)
        exact Nat.le_trans (Nat.mul_le_mul_right t em) (Nat.le_trans mt (Nat.mul_le_mul_left 3 IW))
      | inr ge =>
        obtain ⟨e', he'⟩ := Nat.le.dest ge
        have alt : a' < a := by
          rw [sA]
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self a') (Nat.add_le_add_left (Nat.le_trans (by decide : 1 ≤ 9) h9) a')
        have ihr := IH a' b e' (fun j => A j && !S' g0 j) r' S' fm' alt he'.symm ha' h4 hC''
        have ee : e = e' + m := by
          have x : b + e = b + e' + m := by rw [← hab, sA, ← he']
          have h' : e + b = e' + m + b := by rw [Nat.add_comm e b, x]; lib_nat
          exact LibInt.nadd_right_cancel b h'
        cases ihr with
        | inl l =>
          left
          rw [ee]
          have ex : (e' + m) * t = e' * t + m * t := by lib_nat
          rw [ex]
          have s3 : 3 * gsum (fun g => cntS (fun j => A j && !S' g0 j) (S' g) n) r' + 3 * gsum (fun g => cntS (S' g0) (S' g) n) r'
              = 3 * gsum (fun g => cntS A (S' g) n) r' := by
            rw [sW]
            generalize gsum (fun g => cntS (fun j => A j && !S' g0 j) (S' g) n) r' = X
            generalize gsum (fun g => cntS (S' g0) (S' g) n) r' = Y
            lib_nat
          exact Nat.le_trans (Nat.add_le_add l mt) (by rw [s3]; exact Nat.mul_le_mul_left 3 hW)
        | inr rr =>
          right
          exact Nat.le_trans rr (Nat.add_le_add_left (Nat.mul_le_mul_left _ RW) b)
    · have z : v g0 = 0 := by show cond (affine (fm' g0)) 0 (sz (S' g0) n) = 0; rw [a0]; rfl
      rw [z] at e0
      rw [← e0] at h9
      exact absurd h9 (by decide)

/-- **Peeling, by induction on the domain size.** -/
theorem peel (n t : Nat) (ht : 4 ≤ t) : ∀ (N a b e : Nat) (A : Nat → Bool) (r : Nat) (S : Nat → Nat → Bool)
    (fm : Nat → Nat), a ≤ N → a = b + e → sz A n = a → (∀ g, g < r → fm g < 64) → DomC n r A S (fun g => Fm (fm g)) →
    e * t ≤ 3 * gsum (fun g => cntS A (S g) n) r ∨ b * b ≤ b + (t + 5) * gsum (fun g => cntS A (S g) n) r := by
  intro N
  induction N with
  | zero =>
    intro a b e A r S fm hN hab hA hfm hC
    exact peel_step n t ht a b e A r S fm hab hA hfm hC
      (fun a' _ _ _ _ _ _ hlt => absurd (Nat.lt_of_lt_of_le hlt hN) (Nat.not_lt_zero a'))
  | succ N ih =>
    intro a b e A r S fm hN hab hA hfm hC
    exact peel_step n t ht a b e A r S fm hab hA hfm hC
      (fun a' b' e' A' r' S' fm' hlt => ih a' b' e' A' r' S' fm' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hN)))

theorem sz_true : ∀ n, sz (fun _ => true) n = n
  | 0 => rfl
  | n + 1 => by
    show sz (fun _ => true) n + cond (true && true) 1 0 = n + 1
    rw [sz_true n]; rfl

/-- **The n^(3/2) wire bound for the whole input.** -/
theorem wires32 (n r t b e : Nat) (ht : 4 ≤ t) (hn : n = b + e) (S : Nat → Nat → Bool) (fm : Nat → Nat)
    (hfm : ∀ g, g < r → fm g < 64) (hC : ∀ y : Nat → Bool, xsF (gF n S fm) r y = b2f (cntB y n)) :
    e * t ≤ 3 * gsum (fun g => sz (S g) n) r ∨ b * b ≤ b + (t + 5) * gsum (fun g => sz (S g) n) r := by
  have hD : DomC n r (fun _ => true) S (fun g => Fm (fm g)) := fun y _ => by
    rw [cntS_all (fun _ => true) y n (fun _ _ => rfl)]; exact hC y
  have hA : sz (fun _ => true) n = n := sz_true n
  have eW : gsum (fun g => cntS (fun _ => true) (S g) n) r = gsum (fun g => sz (S g) n) r :=
    gsum_congr _ _ r (fun g _ => cnt_comm (fun _ => true) (S g) n)
  have p := peel n t ht n n b e (fun _ => true) r S fm (Nat.le_refl n) hn hA hfm hD
  rw [eW] at p
  exact p

end LibAccPeel

#print axioms LibAccPeel.cntS_congr_y
#print axioms LibAccPeel.dom_cut
#print axioms LibAccPeel.dom_shrink
#print axioms LibAccPeel.cnt_le_sz
#print axioms LibAccPeel.cnt_comm
#print axioms LibAccPeel.gsum_add2
#print axioms LibAccPeel.cnt_split0
#print axioms LibAccPeel.add_le_cancel
#print axioms LibAccPeel.sq_mono
#print axioms LibAccPeel.mt_le
#print axioms LibAccPeel.peel_step
#print axioms LibAccPeel.peel
#print axioms LibAccPeel.sz_true
#print axioms LibAccPeel.wires32
