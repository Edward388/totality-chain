/-
  lib/acc/AccLineGlue.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3 (B), gluing): from
  many partial polynomial descriptions to one. Two polynomials with at most |S| coefficients that agree on a
  duplicate-free list S agree everywhere (poly_agree). Abstract gluing (line_glue): T is a list of choices, A a
  duplicate-free list of points; each choice tau gives a polynomial p tau with at most D+1 coefficients and g a =
  p tau (a) whenever tau is good at a. If for every point at most B choices are bad, and
  (K+1) · |T| > B · (K+1) + |A| · B and |A| ≥ 2K + D + 1, then g agrees on all of A with one polynomial: choose
  tau0 with at most K bad points; for each a choose tau_a good at a with at most K bad points; they agree on at least
  |A| − 2K ≥ D+1 common good points, so p tau_a = p tau0.
    filterB, mem_filterB, dist_filterB, len_filterB, exists_not, poly_agree, line_glue
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccColDecode

namespace LibAccLineGlue
open DetChain LibRing LibPoly LibKumTower LibInterp LibAccMajVote LibAccMarkov LibAccFFInterp LibAccAxisPoly
open LibAccSZMulti LibAccRowFail LibAccStrongMaj

section
variable {X : Type}

def filterB (c : X → Bool) : List X → List X
  | [] => []
  | x :: l => match c x with
    | true => x :: filterB c l
    | false => filterB c l

theorem mem_filterB (c : X → Bool) (y : X) : ∀ l : List X, y ∈ filterB c l → y ∈ l ∧ c y = true
  | [], h => nomatch h
  | x :: l, h => by
    revert h
    show y ∈ (match c x with | true => x :: filterB c l | false => filterB c l) → _
    cases hx : c x with
    | true =>
      intro h
      cases h with
      | head => exact ⟨List.Mem.head _, hx⟩
      | tail _ h2 => have r := mem_filterB c y l h2; exact ⟨List.Mem.tail _ r.1, r.2⟩
    | false => intro h; have r := mem_filterB c y l h; exact ⟨List.Mem.tail _ r.1, r.2⟩

theorem dist_filterB (c : X → Bool) : ∀ l : List X, Dist l → Dist (filterB c l)
  | [], _ => trivial
  | x :: l, ⟨h1, h2⟩ => by
    show Dist (match c x with | true => x :: filterB c l | false => filterB c l)
    cases c x with
    | true => exact ⟨fun b hb => h1 b (mem_filterB c b l hb).1, dist_filterB c l h2⟩
    | false => exact dist_filterB c l h2

theorem len_filterB (c : X → Bool) : ∀ l : List X, (filterB c l).length = cntB c l
  | [] => rfl
  | x :: l => by
    show (match c x with | true => x :: filterB c l | false => filterB c l).length =
      (match c x with | true => 1 | false => 0) + cntB c l
    cases c x with
    | true => show (filterB c l).length + 1 = 1 + cntB c l; rw [len_filterB c l, Nat.add_comm]
    | false => show (filterB c l).length = 0 + cntB c l; rw [len_filterB c l, Nat.zero_add]

theorem exists_not (c : X → Bool) : ∀ l : List X, cntB c l < l.length → ∃ x, x ∈ l ∧ c x = false
  | [], h => nomatch h
  | x :: l, h => by
    revert h
    show (match c x with | true => 1 | false => 0) + cntB c l < l.length + 1 → _
    cases hx : c x with
    | false => intro _; exact ⟨x, List.Mem.head _, hx⟩
    | true =>
      intro h
      have h' : cntB c l < l.length := by
        rw [Nat.add_comm] at h; exact Nat.lt_of_succ_lt_succ h
      match exists_not c l h' with
      | ⟨y, hy, e⟩ => exact ⟨y, List.Mem.tail _ hy, e⟩

end

variable {R : Type} (F : FFData R)

/-- **Two polynomials agreeing on enough distinct points agree everywhere.** -/
theorem poly_agree (S : List R) (hS : Dist S) (p q : List R) (hp : p.length ≤ S.length) (hq : q.length ≤ S.length)
    (h : ∀ s, s ∈ S → ev F.K p s = ev F.K q s) (z : R) : ev F.K p z = ev F.K q z := by
  let ws := S.map (fun s => (s, ev F.K p s))
  have hws : Dist (nodes ws) := by rw [nodes_map]; exact hS
  have hl : ws.length = S.length := len_mapP _ S
  have h1 := interpF_unique F ws hws p (by rw [hl]; exact hp) (fun x y hxy => by
    have r := mem_map_inv (fun s => ev F.K p s) x y S hxy; rw [r.2]) z
  have h2 := interpF_unique F ws hws q (by rw [hl]; exact hq) (fun x y hxy => by
    have r := mem_map_inv (fun s => ev F.K p s) x y S hxy; rw [r.2]; exact (h x r.1).symm) z
  rw [h1, h2]

/-- **Gluing partial polynomial descriptions.** -/
theorem line_glue {X : Type} (D K B : Nat) (T : List X) (A : List R) (hA : Dist A) (g : R → R) (p : X → List R)
    (hp : ∀ τ, (p τ).length ≤ D + 1) (good : X → R → Bool)
    (hgood : ∀ τ a, good τ a = true → g a = ev F.K (p τ) a)
    (hB : ∀ a, a ∈ A → cntB (fun τ => !(good τ a)) T ≤ B)
    (hT : B * (K + 1) + A.length * B < (K + 1) * T.length) (hAK : 2 * K + (D + 1) ≤ A.length) :
    ∃ τ0, τ0 ∈ T ∧ ∀ a, a ∈ A → g a = ev F.K (p τ0) a := by
  let bad : X → Nat := fun τ => cntB (fun a => !(good τ a)) A
  have htot : sumN bad T ≤ A.length * B := by
    show sumN (fun τ => cntB (fun a => !(good τ a)) A) T ≤ _
    rw [sum_swap (fun τ a => !(good τ a))]
    exact sum_bound (fun a => cntB (fun τ => !(good τ a)) T) B A hB
  have hmk := markov bad (K + 1) T
  have hbig : cntB (fun τ => Nat.ble (K + 1) (bad τ)) T * (K + 1) ≤ A.length * B := Nat.le_trans hmk htot
  -- choices with more than K bad points, or bad at a
  have hsel : ∀ a, a ∈ A → ∃ τ, τ ∈ T ∧ (Nat.ble (K + 1) (bad τ) || !(good τ a)) = false := fun a ha =>
    exists_not _ T (by
      have h1 := cnt_or (fun τ => Nat.ble (K + 1) (bad τ)) (fun τ => !(good τ a)) T
      refine Nat.lt_of_le_of_lt h1 ?_
      generalize hu : cntB (fun τ => Nat.ble (K + 1) (bad τ)) T = u at hbig
      generalize hv : cntB (fun τ => !(good τ a)) T = v
      have hvB : v ≤ B := by rw [← hv]; exact hB a ha
      match Nat.lt_or_ge (u + v) T.length with
      | Or.inl hl => exact hl
      | Or.inr hg =>
        have e1 : (u + v) * (K + 1) = u * (K + 1) + v * (K + 1) := by lib_nat
        have h3 : T.length * (K + 1) ≤ u * (K + 1) + v * (K + 1) := by rw [← e1]; exact Nat.mul_le_mul_right _ hg
        have h4 : u * (K + 1) + v * (K + 1) ≤ A.length * B + B * (K + 1) :=
          Nat.add_le_add hbig (Nat.mul_le_mul_right _ hvB)
        have h5 : A.length * B + B * (K + 1) < T.length * (K + 1) := by
          have e2 : A.length * B + B * (K + 1) = B * (K + 1) + A.length * B := Nat.add_comm _ _
          have e3 : T.length * (K + 1) = (K + 1) * T.length := Nat.mul_comm _ _
          rw [e2, e3]; exact hT
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h3 h4) h5) (Nat.lt_irrefl _))
  have hK : ∀ τ, Nat.ble (K + 1) (bad τ) = false → bad τ ≤ K := fun τ h =>
    match Nat.lt_or_ge (bad τ) (K + 1) with
    | Or.inl hl => Nat.le_of_lt_succ hl
    | Or.inr hg => by rw [Nat.ble_eq_true_of_le hg] at h; exact nomatch h
  have split : ∀ τ a, (Nat.ble (K + 1) (bad τ) || !(good τ a)) = false → bad τ ≤ K ∧ good τ a = true := fun τ a h => by
    cases h1 : Nat.ble (K + 1) (bad τ) with
    | true => rw [h1] at h; exact nomatch h
    | false =>
      rw [h1] at h
      cases h2 : good τ a with
      | true => exact ⟨hK τ h1, rfl⟩
      | false => rw [h2] at h; exact nomatch h
  have hA0 : ∃ a0, a0 ∈ A := match A, hAK with
    | a0 :: _, _ => ⟨a0, List.Mem.head _⟩
  match hA0 with
  | ⟨a0, ha0⟩ =>
    match hsel a0 ha0 with
    | ⟨τ0, hτ0, e0⟩ =>
      refine ⟨τ0, hτ0, fun a ha => ?_⟩
      match hsel a ha with
      | ⟨τa, _, ea⟩ =>
        have s0 := split τ0 a0 e0
        have sa := split τa a ea
        rw [hgood τa a sa.2]
        let S := filterB (fun b => good τ0 b && good τa b) A
        have hcomp := cnt_compl (fun b => good τ0 b && good τa b) A
        have hnot : cntB (fun b => !(good τ0 b && good τa b)) A ≤ bad τ0 + bad τa := by
          refine Nat.le_trans (cnt_mono _ (fun b => !(good τ0 b) || !(good τa b)) (fun b h => by
            cases h1 : good τ0 b <;> cases h2 : good τa b <;> rw [h1, h2] at h <;> first | rfl | exact absurd h (by decide)) A)
            (cnt_or _ _ A)
        have hlen : D + 1 ≤ S.length := by
          show D + 1 ≤ (filterB (fun b => good τ0 b && good τa b) A).length
          rw [len_filterB]
          generalize cntB (fun b => good τ0 b && good τa b) A = u at hcomp ⊢
          generalize cntB (fun b => !(good τ0 b && good τa b)) A = v at hcomp hnot
          have hb := Nat.add_le_add s0.1 sa.1
          generalize bad τ0 = b0 at hnot hb
          generalize bad τa = ba at hnot hb
          rw [← hcomp] at hAK
          match Nat.lt_or_ge u (D + 1) with
          | Or.inr hg => exact hg
          | Or.inl hl =>
            have : u + v < 2 * K + (D + 1) := by
              have h6 : v ≤ 2 * K := by
                have e : 2 * K = K + K := by lib_nat
                rw [e]; exact Nat.le_trans hnot hb
              have h7 := Nat.add_lt_add_of_lt_of_le hl h6
              refine Nat.lt_of_lt_of_le h7 (Nat.le_of_eq ?_)
              lib_nat
            exact absurd (Nat.lt_of_lt_of_le this hAK) (Nat.lt_irrefl _)
        exact poly_agree F S (dist_filterB _ A hA) (p τa) (p τ0) (Nat.le_trans (hp τa) hlen)
          (Nat.le_trans (hp τ0) hlen) (fun s hs => by
            have r := mem_filterB _ s A hs
            have hb : good τ0 s = true ∧ good τa s = true := by
              cases h1 : good τ0 s <;> cases h2 : good τa s <;> rw [h1, h2] at r <;>
                first | exact ⟨rfl, rfl⟩ | exact nomatch r.2
            rw [← hgood τa s hb.2, ← hgood τ0 s hb.1]) a

end LibAccLineGlue

#print axioms LibAccLineGlue.mem_filterB
#print axioms LibAccLineGlue.dist_filterB
#print axioms LibAccLineGlue.len_filterB
#print axioms LibAccLineGlue.exists_not
#print axioms LibAccLineGlue.poly_agree
#print axioms LibAccLineGlue.line_glue
