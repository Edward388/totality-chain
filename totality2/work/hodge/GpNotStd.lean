/-
  hodge/GpNotStd.lean — T41 cycle 1934 (goal G862d): the doubled family character G_p = 14p :: 2·F_p
  (p = 14a + v, v ∈ {3, 5}) is not Shioda-standard at m = 28p:
    not_std   isStd (28p) G_p = false
  Proof. sameMS G_p (std m d a) makes the additive functionals of the two lists equal (sub run backwards).
  Lengths give d = p, so m / d = 28 (DivHand) and the p entries (a + 28k) mod 28p of std lie in the class
  a mod 28. G_p has p − 1 entries ≡ 2 (2(1 + 14k)), one ≡ 14 (14p) and one ≡ 6 or 10 (the special entry),
  so no class mod 28 holds p of its entries.
  Lean 4 core plus hodge/GpNoStep, hodge/DivHand, hodge/CosetSplitC; no axioms.
-/
import hodge.GpNoStep
import hodge.DivHand
import hodge.CosetSplitC

namespace GpNotStd
open FermatGens OpenCerts Fermat25Std Fermat32Open Indecomp QFamPrime GcdHand ModHand OrbitSum FamArith FamBal
  CosetSplitA SubsSum GpNoStep

theorem none_ne_some (y : List Nat) (h : (none : Option (List Nat)) = some y) : False := by cases h

theorem erase1_some (x : Nat) : ∀ l l' : List Nat, erase1 x l = some l' → ∀ f : Nat → Nat, f x + gs f l' = gs f l
  | [], l', h, _ => (none_ne_some _ (show (none : Option (List Nat)) = some l' from h)).elim
  | y :: l, l', h, f => by
    have h' : (if Nat.beq x y = true then some l else (erase1 x l).map (y :: ·)) = some l' := h
    cases hb : Nat.beq x y with
    | true =>
      rw [hb] at h'
      have h2 : some l = some l' := h'
      injection h2 with h3
      subst h3
      show f x + gs f l = f y + gs f l
      rw [beq_eq_h x y hb]
    | false =>
      rw [hb] at h'
      cases he : erase1 x l with
      | none =>
        rw [he] at h'
        exact (none_ne_some _ (show (none : Option (List Nat)) = some l' from h')).elim
      | some l'' =>
        rw [he] at h'
        have h2 : some (y :: l'') = some l' := h'
        injection h2 with h3
        subst h3
        show f x + (f y + gs f l'') = f y + gs f l
        rw [← erase1_some x l l'' he f]; lib_nat

theorem sub_some : ∀ (S c B : List Nat), sub c S = some B → ∀ f : Nat → Nat, gs f S + gs f B = gs f c
  | [], c, B, h, f => by
    have h2 : some c = some B := h
    injection h2 with h3
    subst h3
    show 0 + gs f c = gs f c; lib_nat
  | x :: S, c, B, h, f => by
    have h' : (match erase1 x c with | none => none | some c' => sub c' S) = some B := h
    cases he : erase1 x c with
    | none =>
      rw [he] at h'
      exact (none_ne_some _ (show (none : Option (List Nat)) = some B from h')).elim
    | some c' =>
      rw [he] at h'
      have h2 : sub c' S = some B := h'
      show (f x + gs f S) + gs f B = gs f c
      rw [← erase1_some x c c' he f, ← sub_some S c' B h2 f]; lib_nat

theorem sameMS_gs (c S : List Nat) (h : sameMS c S = true) : ∀ f : Nat → Nat, gs f S = gs f c := by
  have h' : (sub c S == some []) = true := h
  cases hs : sub c S with
  | none =>
    rw [hs] at h'
    exact Bool.noConfusion (show false = true from h')
  | some B =>
    cases B with
    | nil =>
      intro f
      have e := sub_some S c [] hs f
      rw [← e]; show gs f S = gs f S + 0; rfl
    | cons b B' =>
      rw [hs] at h'
      exact Bool.noConfusion (show false = true from h')

theorem loop_gs (h : Nat → Nat) : ∀ (n : Nat) (acc : List Nat), gs h (List.range.loop n acc) = sumF h n + gs h acc
  | 0, acc => by show gs h acc = 0 + gs h acc; lib_nat
  | n + 1, acc => by
    show gs h (List.range.loop n (n :: acc)) = (sumF h n + h n) + gs h acc
    rw [loop_gs h n (n :: acc)]
    show sumF h n + (h n + gs h acc) = _
    lib_nat

theorem gs_range (h : Nat → Nat) (n : Nat) : gs h (List.range n) = sumF h n := by
  show gs h (List.range.loop n []) = sumF h n
  rw [loop_gs] <;> rfl

theorem gs_append (f : Nat → Nat) : ∀ L L' : List Nat, gs f (L ++ L') = gs f L + gs f L'
  | [], L' => by show gs f L' = 0 + gs f L'; lib_nat
  | x :: L, L' => by
    show f x + gs f (L ++ L') = (f x + gs f L) + gs f L'
    rw [gs_append f L L']; lib_nat

theorem gs_std (f : Nat → Nat) (m d a : Nat) :
    gs f (std m d a) = sumF (fun k => f ((a + k * (m / d)) % m)) d + f ((m * m - d * a) % m) := by
  show gs f (((List.range d).map (fun k => (a + k * (m / d)) % m)) ++ [(m * m - d * a) % m]) = _
  rw [gs_append, GpNoStep.gs_map, gs_range] <;> rfl

theorem any_false (P : Nat → Bool) (h : ∀ x, P x = false) : ∀ L : List Nat, L.any P = false
  | [] => rfl
  | x :: L => by
    show (P x || L.any P) = false
    rw [h x, any_false P h L] <;> rfl

theorem and_false' (b : Bool) : (b && false) = false := by cases b <;> rfl

theorem sumF_one (f : Nat → Nat) (h : ∀ k, f k = 1) : ∀ n, sumF f n = n
  | 0 => rfl
  | n + 1 => by show sumF f n + f n = n + 1; rw [sumF_one f h n, h n]

theorem gs_congr_mem (g h : Nat → Nat) : ∀ L : List Nat, (∀ x, x ∈ L → g x = h x) → gs g L = gs h L
  | [], _ => rfl
  | x :: L, hx => by
    show g x + gs g L = h x + gs h L
    rw [hx x (List.Mem.head _), gs_congr_mem g h L (fun y hy => hx y (List.Mem.tail _ hy))]

theorem gs_lin3 (u w z : Nat → Nat) (α β γ : Nat) : ∀ L : List Nat,
    gs (fun x => u x * α + w x * β + z x * γ) L = gs u L * α + gs w L * β + gs z L * γ
  | [] => by show 0 = 0 * α + 0 * β + 0 * γ; lib_nat
  | x :: L => by
    show (u x * α + w x * β + z x * γ) + gs (fun x => u x * α + w x * β + z x * γ) L
      = (u x + gs u L) * α + (w x + gs w L) * β + (z x + gs z L) * γ
    rw [gs_lin3 u w z α β γ L]; lib_nat

/-- class indicator mod 28 -/
def fr (r y : Nat) : Nat := if Nat.beq (y % 28) r then 1 else 0

theorem fr_congr (r y z : Nat) (h : y % 28 = z % 28) : fr r y = fr r z := by
  unfold fr; rw [h]

theorem fr_one (r y : Nat) (h : y % 28 = r) : fr r y = 1 := by
  unfold fr; rw [h, beq_refl_h r] <;> rfl

theorem fr_val (r y : Nat) (hy : y < 28) : fr r y = if Nat.beq y r then 1 else 0 := by
  unfold fr; rw [mod_lt' y 28 hy]

theorem mod_mod28 (p x : Nat) (hp : 0 < p) : (x % (28 * p)) % 28 = x % 28 := by
  have h28p : 0 < 28 * p := Nat.mul_pos (Nat.succ_pos 27) hp
  have ⟨q, hq⟩ := div_mod (28 * p) h28p (x + 1) x (Nat.lt_succ_self x)
  have e : x % 28 = (x % (28 * p) + (p * q) * 28) % 28 := by
    conv => lhs; rw [hq]
    rw [show x % (28 * p) + 28 * p * q = x % (28 * p) + (p * q) * 28 by lib_nat]
  rw [e, add_mul_mod' _ 28 (Nat.succ_pos 27)]

/-- the pointwise class of 2x for x ∈ Fq -/
theorem pt (a v i0 rs r : Nat) (hv : v = 3 ∨ v = 5) (hs : (2 * sst (14 * a + v) i0) % 28 = rs % 28)
    (hh : (2 * (7 * (14 * a + v))) % 28 = 14 % 28) :
    ∀ x, x ∈ Fq (14 * a + v) i0 → fr r (2 * x)
      = io (14 * a + v) i0 x * fr r 2 + isp (14 * a + v) i0 x * fr r rs + ih (14 * a + v) x * fr r 14 := by
  intro x hx
  have hx' : x ∈ 7 * (14 * a + v) :: fam (14 * a + v) i0 := hx
  cases hx' with
  | head =>
    have ⟨e1, e2, e3⟩ := kind_half a v i0
    rw [e1, e2, e3, fr_congr r _ 14 hh]; lib_nat
  | tail _ hf =>
    rcases fam_kind _ i0 x hf with e | ⟨k, _, _, e⟩
    · subst e
      have ⟨e1, e2, e3⟩ := kind_sst a v i0 hv
      rw [e1, e2, e3, fr_congr r _ rs hs]; lib_nat
    · subst e
      have ⟨e1, e2, e3⟩ := kind_ord a v i0 k hv
      have hk : (2 * (1 + 14 * k)) % 28 = 2 % 28 := by
        rw [show 2 * (1 + 14 * k) = 2 + k * 28 by lib_nat, add_mul_mod' 2 28 (Nat.succ_pos 27)]
      rw [e1, e2, e3, fr_congr r _ 2 hk]; lib_nat

theorem no_big (p x : Nat) (h : p + x + 1 = p) : False := by
  have h1 : p < p + x + 1 := Nat.lt_succ_of_le (Nat.le_add_right p x)
  rw [h] at h1
  exact Nat.lt_irrefl p h1

theorem small (p x c : Nat) (hp : 2 ≤ p) (hc : c ≤ 1) (h : p + x = c) : False := by
  have h1 : p ≤ c := by rw [← h]; exact Nat.le_add_right p x
  exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_trans hp (Nat.le_trans h1 hc)))

/-- the class count on both sides cannot match -/
theorem count_ne (p fl G rs r : Nat) (hp : 2 ≤ p) (hrs : rs = 6 ∨ rs = 10) (hG : G + 1 = p)
    (h : p + fl = G * (if Nat.beq 2 r = true then 1 else 0) + 1 * (if Nat.beq rs r = true then 1 else 0)
      + 1 * (if Nat.beq 14 r = true then 1 else 0)) : False := by
  have n2s : rs ≠ 2 := by rcases hrs with e | e <;> subst e <;> exact CosetSplitC.nat_ne _ _ rfl
  have n14s : rs ≠ 14 := by rcases hrs with e | e <;> subst e <;> exact CosetSplitC.nat_ne _ _ rfl
  have n2 : (2 : Nat) ≠ 14 := CosetSplitC.nat_ne _ _ rfl
  cases e2 : Nat.beq 2 r <;> cases es : Nat.beq rs r <;> cases e14 : Nat.beq 14 r <;> rw [e2, es, e14] at h
  · have h' : p + fl = G * 0 + 1 * 0 + 1 * 0 := h
    exact small p fl 0 hp (Nat.zero_le 1) (by rw [h']; lib_nat)
  · have h' : p + fl = G * 0 + 1 * 0 + 1 * 1 := h
    exact small p fl 1 hp (Nat.le_refl 1) (by rw [h']; lib_nat)
  · have h' : p + fl = G * 0 + 1 * 1 + 1 * 0 := h
    exact small p fl 1 hp (Nat.le_refl 1) (by rw [h']; lib_nat)
  · exact n14s ((beq_eq_h _ _ es).trans (beq_eq_h _ _ e14).symm)
  · have h' : p + fl = G * 1 + 1 * 0 + 1 * 0 := h
    exact no_big p fl (calc p + fl + 1 = (G * 1 + 1 * 0 + 1 * 0) + 1 := by rw [h']
      _ = G + 1 := by lib_nat
      _ = p := hG)
  · exact n2 ((beq_eq_h _ _ e2).trans (beq_eq_h _ _ e14).symm)
  · exact n2s ((beq_eq_h _ _ es).trans (beq_eq_h _ _ e2).symm)
  · exact n2s ((beq_eq_h _ _ es).trans (beq_eq_h _ _ e2).symm)

/-- **G862d: G_p is not standard.** -/
theorem not_std (a v i0 K : Nat) (eK : K = 7 * (14 * a + v)) (hv : v = 3 ∨ v = 5) (hi : i0 < 14 * a + v) :
    isStd ((K + K) + (K + K)) ((K + K) :: (fam (14 * a + v) i0).map (fun x => 2 * x)) = false := by
  have hp : 0 < 14 * a + v := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  have hp2 : 2 ≤ 14 * a + v := by
    rcases hv with h | h <;> subst h
    · exact Nat.le_trans (Nat.le.intro (k := 1) rfl) (Nat.le_add_left 3 (14 * a))
    · exact Nat.le_trans (Nat.le.intro (k := 3) rfl) (Nat.le_add_left 5 (14 * a))
  have ⟨rs, hrs, hs⟩ : ∃ rs, (rs = 6 ∨ rs = 10) ∧ (2 * sst (14 * a + v) i0) % 28 = rs % 28 := by
    rcases hv with h | h <;> subst h
    · refine ⟨10, Or.inr rfl, ?_⟩
      unfold sst
      rw [show 2 * (1 + 14 * i0 + 6 * (14 * a + 3)) = 10 + (1 + i0 + 6 * a) * 28 by lib_nat,
        add_mul_mod' 10 28 (Nat.succ_pos 27)]
    · refine ⟨6, Or.inl rfl, ?_⟩
      unfold sst
      rw [show 2 * (1 + 14 * i0 + 6 * (14 * a + 5)) = 6 + (2 + i0 + 6 * a) * 28 by lib_nat,
        add_mul_mod' 6 28 (Nat.succ_pos 27)]
  have hh : (2 * (7 * (14 * a + v))) % 28 = 14 % 28 := by
    rcases hv with h | h <;> subst h
    · rw [show 2 * (7 * (14 * a + 3)) = 14 + (7 * a + 1) * 28 by lib_nat, add_mul_mod' 14 28 (Nat.succ_pos 27)]
    · rw [show 2 * (7 * (14 * a + 5)) = 14 + (7 * a + 2) * 28 by lib_nat, add_mul_mod' 14 28 (Nat.succ_pos 27)]
  have em : (K + K) + (K + K) = 28 * (14 * a + v) := by rw [eK]; lib_nat
  have ec : (K + K) :: (fam (14 * a + v) i0).map (fun x => 2 * x) = (Fq (14 * a + v) i0).map (fun x => 2 * x) := by
    show (K + K) :: _ = (2 * (7 * (14 * a + v))) :: _
    rw [eK, show 2 * (7 * (14 * a + v)) = 7 * (14 * a + v) + 7 * (14 * a + v) by lib_nat]
  have tI := tot_isp a v i0 hv hi
  have tH := tot_ih a v i0 hv hi
  have tO := tot_io a v i0 hv hi
  have lF : (Fq (14 * a + v) i0).length = 14 * a + v + 1 := by
    rw [← len_counts (14 * a + v) i0 (Fq (14 * a + v) i0), tI, tH, tO]
  have same_false : ∀ d b, sameMS ((K + K) :: (fam (14 * a + v) i0).map (fun x => 2 * x))
      (std ((K + K) + (K + K)) d b) = false := by
    intro d b
    cases hsm : sameMS ((K + K) :: (fam (14 * a + v) i0).map (fun x => 2 * x)) (std ((K + K) + (K + K)) d b) with
    | false => rfl
    | true =>
      exfalso
      have G := sameMS_gs _ _ hsm
      rw [ec, em] at G
      -- lengths: d = p
      have G1 := G (fun _ => 1)
      rw [gs_std, GpNoStep.gs_map, ← len_gs, lF] at G1
      have e1 : sumF (fun _ => 1) d + 1 = 14 * a + v + 1 := G1
      rw [sumF_const' 1 d, show d * 1 = d by lib_nat] at e1
      have ed : d = 14 * a + v := Nat.succ.inj e1
      subst ed
      -- class count mod 28
      have G2 := G (fr (b % 28))
      rw [gs_std, DivHand.mul_div' _ hp 28, GpNoStep.gs_map] at G2
      have hterm : ∀ k, fr (b % 28) ((b + k * 28) % (28 * (14 * a + v))) = 1 := fun k =>
        fr_one _ _ (by rw [mod_mod28 _ _ hp, add_mul_mod' b 28 (Nat.succ_pos 27) k])
      rw [sumF_one _ hterm] at G2
      rw [gs_congr_mem _ _ _ (pt a v i0 rs (b % 28) hv hs hh), gs_lin3] at G2
      rw [tI, tH] at G2
      have hb28 : b % 28 < 28 := Nat.mod_lt _ (Nat.succ_pos 27)
      have v2 : fr (b % 28) 2 = if Nat.beq 2 (b % 28) then 1 else 0 := fr_val _ 2 (Nat.le.intro (k := 25) rfl)
      have vs : fr (b % 28) rs = if Nat.beq rs (b % 28) then 1 else 0 := by
        rcases hrs with e | e <;> subst e
        · exact fr_val _ 6 (Nat.le.intro (k := 21) rfl)
        · exact fr_val _ 10 (Nat.le.intro (k := 17) rfl)
      have v14 : fr (b % 28) 14 = if Nat.beq 14 (b % 28) then 1 else 0 := fr_val _ 14 (Nat.le.intro (k := 13) rfl)
      rw [v2, vs, v14] at G2
      exact count_ne _ _ _ rs (b % 28) hp2 hrs tO G2
  unfold isStd
  apply any_false
  intro d
  show (Nat.blt 1 d && Nat.beq (((K + K) + (K + K)) % d) 0 && (List.range ((K + K) + (K + K))).any
    (fun b => sameMS ((K + K) :: (fam (14 * a + v) i0).map (fun x => 2 * x)) (std ((K + K) + (K + K)) d b))) = false
  rw [any_false _ (fun b => same_false d b)]
  exact and_false' _

end GpNotStd

#print axioms GpNotStd.none_ne_some
#print axioms GpNotStd.erase1_some
#print axioms GpNotStd.sub_some
#print axioms GpNotStd.sameMS_gs
#print axioms GpNotStd.loop_gs
#print axioms GpNotStd.gs_range
#print axioms GpNotStd.gs_append
#print axioms GpNotStd.gs_std
#print axioms GpNotStd.any_false
#print axioms GpNotStd.and_false'
#print axioms GpNotStd.sumF_one
#print axioms GpNotStd.gs_congr_mem
#print axioms GpNotStd.gs_lin3
#print axioms GpNotStd.fr_congr
#print axioms GpNotStd.fr_one
#print axioms GpNotStd.fr_val
#print axioms GpNotStd.mod_mod28
#print axioms GpNotStd.pt
#print axioms GpNotStd.no_big
#print axioms GpNotStd.small
#print axioms GpNotStd.count_ne
#print axioms GpNotStd.not_std
