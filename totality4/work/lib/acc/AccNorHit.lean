/-
  lib/acc/AccNorHit.lean — T46 shared library (P vs NP cell 5' round 1702, wall W2' route (x1)). Deterministic greedy
  hitting with costs: gates g < G cost c g with total cost at most W; a family Fs of gate sets (Bool predicates), each
  with at least f > 0 gates below G. Averaging (avg) finds a gate whose number of containing sets d satisfies
  |Fs| f c ≤ d W; a phase of such picks (phase) halves the family at cost at most 2 W / f; k phases (hit_kill) hit every
  set when |Fs| < 2^k, at total cost f · cost ≤ 2 W k. Used to switch off all upper-layer zero tests of large fan-in
  by fixing the supports of the chosen lower gates.
    sumN, cntB, deg, hitB, remF, costH, BigAll, sumN_add, sumN_mulR, sumN_congr, sum_deg, big_le, len_rem1, remF_cons,
    remF_nil, remF_app, big_rem, avg, phase, mul_cancel_le, hit_kill
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace LibAccNorHit

/-- Σ_{g < G} d g. -/
def sumN (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | G + 1 => sumN d G + d G

/-- number of g < G with F g. -/
def cntB (G : Nat) (F : Nat → Bool) : Nat := sumN (fun g => cond (F g) 1 0) G

/-- number of sets in Fs containing g. -/
def deg : List (Nat → Bool) → Nat → Nat
  | [], _ => 0
  | F :: Fs, g => cond (F g) 1 0 + deg Fs g

def hitB : List Nat → (Nat → Bool) → Bool
  | [], _ => false
  | h :: H, F => F h || hitB H F

/-- the sets not hit by H. -/
def remF (H : List Nat) : List (Nat → Bool) → List (Nat → Bool)
  | [] => []
  | F :: Fs => cond (hitB H F) (remF H Fs) (F :: remF H Fs)

def costH (c : Nat → Nat) : List Nat → Nat
  | [] => 0
  | h :: H => c h + costH c H

def BigAll (G f : Nat) : List (Nat → Bool) → Prop
  | [] => True
  | F :: Fs => f ≤ cntB G F ∧ BigAll G f Fs

/-- Σ over the family of cntB. -/
def sumC (G : Nat) : List (Nat → Bool) → Nat
  | [] => 0
  | F :: Fs => cntB G F + sumC G Fs

theorem sumN_add (a b : Nat → Nat) : ∀ G, sumN (fun g => a g + b g) G = sumN a G + sumN b G
  | 0 => rfl
  | G + 1 => by
    show sumN (fun g => a g + b g) G + (a G + b G) = (sumN a G + a G) + (sumN b G + b G)
    rw [sumN_add a b G]
    generalize sumN a G = x; generalize sumN b G = y
    rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc (a G) y, Nat.add_comm (a G) y, Nat.add_assoc y]

theorem add_mul' (a b : Nat) : ∀ c, (a + b) * c = a * c + b * c
  | 0 => rfl
  | c + 1 => by
    show (a + b) * c + (a + b) = (a * c + a) + (b * c + b)
    rw [add_mul' a b c]
    generalize a * c = x; generalize b * c = y
    rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc y a b, Nat.add_comm y a, Nat.add_assoc a y b]

theorem sumN_mulR (a : Nat → Nat) (W : Nat) : ∀ G, sumN (fun g => a g * W) G = sumN a G * W
  | 0 => (Nat.zero_mul W).symm
  | G + 1 => by
    show sumN (fun g => a g * W) G + a G * W = (sumN a G + a G) * W
    rw [sumN_mulR a W G, add_mul']

theorem sumN_congr (a b : Nat → Nat) : ∀ G, (∀ g, g < G → a g = b g) → sumN a G = sumN b G
  | 0, _ => rfl
  | G + 1, h => by
    show sumN a G + a G = sumN b G + b G
    rw [sumN_congr a b G (fun g hg => h g (Nat.lt_succ_of_lt hg)), h G (Nat.lt_succ_self G)]

theorem sumN_le (a b : Nat → Nat) : ∀ G, (∀ g, g < G → a g ≤ b g) → sumN a G ≤ sumN b G
  | 0, _ => Nat.le_refl 0
  | G + 1, h => Nat.add_le_add (sumN_le a b G (fun g hg => h g (Nat.lt_succ_of_lt hg))) (h G (Nat.lt_succ_self G))

theorem sum_deg (G : Nat) : ∀ Fs, sumN (deg Fs) G = sumC G Fs
  | [] => by
    show sumN (fun _ => 0) G = 0
    induction G with
    | zero => rfl
    | succ G ih => show sumN (fun _ => 0) G + 0 = 0; rw [ih]
  | F :: Fs => by
    show sumN (fun g => cond (F g) 1 0 + deg Fs g) G = cntB G F + sumC G Fs
    rw [sumN_add, sum_deg G Fs]; rfl

theorem big_le (G f : Nat) : ∀ Fs, BigAll G f Fs → Fs.length * f ≤ sumC G Fs
  | [], _ => by rw [List.length_nil, Nat.zero_mul]; exact Nat.le_refl 0
  | F :: Fs, ⟨h1, h2⟩ => by
    rw [List.length_cons, add_mul', Nat.one_mul, Nat.add_comm]
    exact Nat.add_le_add h1 (big_le G f Fs h2)

theorem len_rem1 (g : Nat) : ∀ Fs, (remF [g] Fs).length + deg Fs g = Fs.length
  | [] => rfl
  | F :: Fs => by
    have ih := len_rem1 g Fs
    show (cond (F g || false) (remF [g] Fs) (F :: remF [g] Fs)).length + (cond (F g) 1 0 + deg Fs g) = Fs.length + 1
    cases F g with
    | true =>
      show (remF [g] Fs).length + (1 + deg Fs g) = Fs.length + 1
      rw [← ih, Nat.add_comm 1, Nat.add_assoc]
    | false =>
      show (remF [g] Fs).length + 1 + (0 + deg Fs g) = Fs.length + 1
      rw [← ih, Nat.zero_add, Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc]

theorem remF_nil : ∀ Fs, remF [] Fs = Fs
  | [] => rfl
  | F :: Fs => by
    show cond false (remF [] Fs) (F :: remF [] Fs) = F :: Fs
    rw [remF_nil Fs]; rfl

theorem remF_cons (g : Nat) (H : List Nat) : ∀ Fs, remF (g :: H) Fs = remF H (remF [g] Fs)
  | [] => rfl
  | F :: Fs => by
    show cond (F g || hitB H F) (remF (g :: H) Fs) (F :: remF (g :: H) Fs) =
      remF H (cond (F g || false) (remF [g] Fs) (F :: remF [g] Fs))
    cases F g with
    | true => exact remF_cons g H Fs
    | false =>
      show cond (hitB H F) (remF (g :: H) Fs) (F :: remF (g :: H) Fs) =
        cond (hitB H F) (remF H (remF [g] Fs)) (F :: remF H (remF [g] Fs))
      rw [remF_cons g H Fs]

theorem remF_app : ∀ (H1 H2 : List Nat) Fs, remF (H1 ++ H2) Fs = remF H2 (remF H1 Fs)
  | [], H2, Fs => by rw [List.nil_append, remF_nil]
  | g :: H1, H2, Fs => by
    show remF (g :: (H1 ++ H2)) Fs = remF H2 (remF (g :: H1) Fs)
    rw [remF_cons g (H1 ++ H2), remF_app H1 H2, remF_cons g H1]

theorem big_rem (G f : Nat) (H : List Nat) : ∀ Fs, BigAll G f Fs → BigAll G f (remF H Fs)
  | [], _ => trivial
  | F :: Fs, ⟨h1, h2⟩ => by
    show BigAll G f (cond (hitB H F) (remF H Fs) (F :: remF H Fs))
    cases hitB H F with
    | true => exact big_rem G f H Fs h2
    | false => exact ⟨h1, big_rem G f H Fs h2⟩

theorem costH_app (c : Nat → Nat) : ∀ H1 H2, costH c (H1 ++ H2) = costH c H1 + costH c H2
  | [], H2 => by rw [List.nil_append]; exact (Nat.zero_add _).symm
  | h :: H1, H2 => by
    rw [List.cons_append]
    show c h + costH c (H1 ++ H2) = c h + costH c H1 + costH c H2
    rw [costH_app c H1 H2, Nat.add_assoc]

def min1 : Nat → Nat
  | 0 => 0
  | _ + 1 => 1

theorem add_eq_zero' {a b : Nat} (h : a + b = 0) : a = 0 ∧ b = 0 := by
  cases b with
  | zero => exact ⟨h, rfl⟩
  | succ b => exact Nat.noConfusion h

theorem zero_of_min1 (d : Nat → Nat) : ∀ G, sumN (fun g => min1 (d g)) G = 0 → sumN d G = 0
  | 0, _ => rfl
  | G + 1, h => by
    have h2 := add_eq_zero' h
    show sumN d G + d G = 0
    rw [zero_of_min1 d G h2.1]
    have h3 : min1 (d G) = 0 := h2.2
    cases e : d G with
    | zero => rfl
    | succ x => rw [e] at h3; exact Nat.noConfusion h3

theorem le_zero_eq {a : Nat} (h : a ≤ 0) : a = 0 := by
  cases a with
  | zero => rfl
  | succ a => exact absurd h (Nat.not_succ_le_zero a)

theorem le_of_add_le {a b c : Nat} (h : a + b ≤ c) (h2 : c ≤ a) : b = 0 := by
  cases b with
  | zero => rfl
  | succ b =>
    exact absurd (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos b)) (Nat.le_trans h h2)) (Nat.lt_irrefl a)

/-- **averaging**: some gate is good. -/
theorem avg (A W : Nat) (c d : Nat → Nat) (G : Nat) (hc : sumN c G ≤ W) (hd : A ≤ sumN d G) (hA : 0 < A) :
    ∃ g, g < G ∧ 0 < d g ∧ A * c g ≤ d g * W := by
  have key : ∀ G', G' ≤ G → (∃ g, g < G' ∧ 0 < d g ∧ A * c g ≤ d g * W) ∨
      (∀ g, g < G' → d g * W + min1 (d g) ≤ A * c g) := by
    intro G'
    induction G' with
    | zero => intro _; exact Or.inr (fun g hg => absurd hg (Nat.not_lt_zero g))
    | succ G' ih =>
      intro hle
      cases ih (Nat.le_of_succ_le hle) with
      | inl h => obtain ⟨g, hg, h1, h2⟩ := h; exact Or.inl ⟨g, Nat.lt_succ_of_lt hg, h1, h2⟩
      | inr h =>
        cases e : d G' with
        | zero =>
          refine Or.inr (fun g hg => ?_)
          cases Nat.lt_or_ge g G' with
          | inl hl => exact h g hl
          | inr hge =>
            have : g = G' := Nat.le_antisymm (Nat.le_of_lt_succ hg) hge
            rw [this, e, Nat.zero_mul]; exact Nat.zero_le _
        | succ x =>
          cases Nat.lt_or_ge (d G' * W) (A * c G') with
          | inl hl =>
            refine Or.inr (fun g hg => ?_)
            cases Nat.lt_or_ge g G' with
            | inl hl2 => exact h g hl2
            | inr hge =>
              have : g = G' := Nat.le_antisymm (Nat.le_of_lt_succ hg) hge
              rw [this, e]
              rw [e] at hl
              exact hl
          | inr hge => exact Or.inl ⟨G', Nat.lt_succ_self G', by rw [e]; exact Nat.succ_pos x, hge⟩
  cases key G (Nat.le_refl G) with
  | inl h => exact h
  | inr h =>
    exfalso
    have s1 := sumN_le (fun g => d g * W + min1 (d g)) (fun g => A * c g) G h
    rw [sumN_add, sumN_mulR] at s1
    have s2 : sumN (fun g => A * c g) G = A * sumN c G := by
      rw [show sumN (fun g => A * c g) G = sumN (fun g => c g * A) G from
        sumN_congr _ _ G (fun g _ => Nat.mul_comm A (c g)), sumN_mulR, Nat.mul_comm]
    rw [s2] at s1
    have s3 : A * sumN c G ≤ sumN d G * W :=
      Nat.le_trans (Nat.mul_le_mul_left A hc) (Nat.mul_le_mul_right W hd)
    have z := le_of_add_le s1 s3
    have z2 := zero_of_min1 d G z
    rw [z2] at hd
    exact absurd (Nat.lt_of_lt_of_le hA hd) (Nat.lt_irrefl 0)

theorem mul_assoc' (a b : Nat) : ∀ c, a * (b * c) = a * b * c
  | 0 => rfl
  | c + 1 => by
    show a * (b * c + b) = a * b * c + a * b
    rw [Nat.left_distrib, mul_assoc' a b c]

theorem mul4 (f N c len d W : Nat) (hN : N ≤ 2 * len) (h : len * f * c ≤ d * W) : f * N * c ≤ 2 * (d * W) := by
  have e1 : f * N * c ≤ f * (2 * len) * c := Nat.mul_le_mul_right c (Nat.mul_le_mul_left f hN)
  have e2 : f * (2 * len) * c = 2 * (len * f * c) := by
    rw [Nat.mul_comm f (2 * len), ← mul_assoc' 2 len f, ← mul_assoc' 2 (len * f) c]
  exact Nat.le_trans e1 (by rw [e2]; exact Nat.mul_le_mul_left 2 h)

/-- **one phase**: greedy picks until at most half of N sets are left. -/
theorem phase (G f W N : Nat) (c : Nat → Nat) (hc : sumN c G ≤ W) (hf : 0 < f) :
    ∀ fuel Fs, Fs.length ≤ fuel → BigAll G f Fs → ∃ H, 2 * (remF H Fs).length ≤ N ∧
      f * N * costH c H + 2 * W * (remF H Fs).length ≤ 2 * W * Fs.length
  | 0, Fs, hl, _ => by
    have : Fs.length = 0 := le_zero_eq hl
    refine ⟨[], ?_, ?_⟩
    · rw [remF_nil, this]; exact Nat.zero_le N
    · rw [remF_nil]; show f * N * 0 + _ ≤ _; rw [Nat.mul_zero, Nat.zero_add]; exact Nat.le_refl _
  | fuel + 1, Fs, hl, hb => by
    cases Nat.lt_or_ge N (2 * Fs.length) with
    | inr hge =>
      refine ⟨[], ?_, ?_⟩
      · rw [remF_nil]; exact hge
      · rw [remF_nil]; show f * N * 0 + _ ≤ _; rw [Nat.mul_zero, Nat.zero_add]; exact Nat.le_refl _
    | inl hlt =>
      have hpos : 0 < Fs.length := by
        cases e : Fs.length with
        | zero => rw [e] at hlt; exact absurd hlt (Nat.not_lt_zero N)
        | succ x => exact Nat.succ_pos x
      have hA : 0 < Fs.length * f := Nat.mul_le_mul hpos hf
      have hd : Fs.length * f ≤ sumN (deg Fs) G := by rw [sum_deg]; exact big_le G f Fs hb
      obtain ⟨g, _, hdg, hgood⟩ := avg (Fs.length * f) W c (deg Fs) G hc hd hA
      have hlen := len_rem1 g Fs
      have hl' : (remF [g] Fs).length ≤ fuel := by
        have : (remF [g] Fs).length < Fs.length := by
          rw [← hlen]; exact Nat.lt_add_of_pos_right hdg
        exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le this hl)
      obtain ⟨H', h1, h2⟩ := phase G f W N c hc hf fuel (remF [g] Fs) hl' (big_rem G f [g] Fs hb)
      refine ⟨g :: H', ?_, ?_⟩
      · rw [remF_cons]; exact h1
      · rw [remF_cons]
        show f * N * (c g + costH c H') + 2 * W * (remF H' (remF [g] Fs)).length ≤ 2 * W * Fs.length
        have m := mul4 f N (c g) Fs.length (deg Fs g) W (Nat.le_of_lt hlt) hgood
        rw [Nat.left_distrib, Nat.add_assoc, ← hlen, Nat.left_distrib (2 * W)]
        have e3 : 2 * (deg Fs g * W) = 2 * W * deg Fs g := by
          rw [Nat.mul_comm (deg Fs g) W, mul_assoc']
        rw [e3] at m
        rw [Nat.add_comm (2 * W * (remF [g] Fs).length)]
        exact Nat.add_le_add m h2

theorem mul_cancel_le (a b n : Nat) (hn : 0 < n) (h : a * n ≤ b * n) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr hge => exact hge
  | inl hlt =>
    exfalso
    have : b * n < a * n := by
      rw [Nat.mul_comm b, Nat.mul_comm a]
      cases n with
      | zero => exact absurd hn (Nat.lt_irrefl 0)
      | succ n' =>
        rw [Nat.succ_mul, Nat.succ_mul]
        exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left n' (Nat.le_of_lt hlt)) hlt
    exact absurd (Nat.lt_of_lt_of_le this h) (Nat.lt_irrefl _)

/-- **greedy hitting**: |Fs| < 2^k sets of ≥ f gates are all hit at cost f · cost ≤ 2 W k. -/
theorem hit_kill (G f W : Nat) (c : Nat → Nat) (hc : sumN c G ≤ W) (hf : 0 < f) :
    ∀ k Fs, Fs.length < 2 ^ k → BigAll G f Fs → ∃ H, remF H Fs = [] ∧ f * costH c H ≤ 2 * W * k
  | 0, Fs, hl, _ => by
    have : Fs = [] := by
      cases Fs with
      | nil => rfl
      | cons F Fs => exact absurd hl (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le _)))
    exact ⟨[], by rw [remF_nil, this], by show f * 0 ≤ _; rw [Nat.mul_zero]; exact Nat.zero_le _⟩
  | k + 1, Fs, hl, hb => by
    cases e : Fs.length with
    | zero =>
      have : Fs = [] := by
        cases Fs with
        | nil => rfl
        | cons F Fs => exact Nat.noConfusion e
      exact ⟨[], by rw [remF_nil, this], by show f * 0 ≤ _; rw [Nat.mul_zero]; exact Nat.zero_le _⟩
    | succ x =>
      obtain ⟨H1, h1, h2⟩ := phase G f W Fs.length c hc hf Fs.length Fs (Nat.le_refl _) hb
      have hr : (remF H1 Fs).length < 2 ^ k := by
        have : 2 * (remF H1 Fs).length < 2 * 2 ^ k := by
          rw [Nat.pow_succ, Nat.mul_comm] at hl; exact Nat.lt_of_le_of_lt h1 hl
        cases Nat.lt_or_ge (remF H1 Fs).length (2 ^ k) with
        | inl h => exact h
        | inr h => exact absurd this (Nat.not_lt_of_ge (Nat.mul_le_mul_left 2 h))
      obtain ⟨H2, h3, h4⟩ := hit_kill G f W c hc hf k (remF H1 Fs) hr (big_rem G f H1 Fs hb)
      refine ⟨H1 ++ H2, by rw [remF_app]; exact h3, ?_⟩
      have h5 : f * costH c H1 ≤ 2 * W := by
        have : f * Fs.length * costH c H1 ≤ 2 * W * Fs.length := Nat.le_trans (Nat.le_add_right _ _) h2
        apply mul_cancel_le _ _ Fs.length (by rw [e]; exact Nat.succ_pos x)
        rw [← mul_assoc' f (costH c H1), Nat.mul_comm (costH c H1), mul_assoc']; exact this
      rw [costH_app, Nat.left_distrib, Nat.mul_succ]
      rw [Nat.add_comm (2 * W * k)]
      exact Nat.add_le_add h5 h4

end LibAccNorHit

#print axioms LibAccNorHit.sumN_add
#print axioms LibAccNorHit.add_mul'
#print axioms LibAccNorHit.sumN_mulR
#print axioms LibAccNorHit.sumN_congr
#print axioms LibAccNorHit.sumN_le
#print axioms LibAccNorHit.sum_deg
#print axioms LibAccNorHit.big_le
#print axioms LibAccNorHit.len_rem1
#print axioms LibAccNorHit.remF_nil
#print axioms LibAccNorHit.remF_cons
#print axioms LibAccNorHit.remF_app
#print axioms LibAccNorHit.big_rem
#print axioms LibAccNorHit.costH_app
#print axioms LibAccNorHit.add_eq_zero'
#print axioms LibAccNorHit.zero_of_min1
#print axioms LibAccNorHit.le_zero_eq
#print axioms LibAccNorHit.le_of_add_le
#print axioms LibAccNorHit.avg
#print axioms LibAccNorHit.mul_assoc'
#print axioms LibAccNorHit.mul4
#print axioms LibAccNorHit.phase
#print axioms LibAccNorHit.mul_cancel_le
#print axioms LibAccNorHit.hit_kill
