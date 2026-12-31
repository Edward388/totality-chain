/-
  lib/acc/AccGTThm313.lean — T46 shared library, P vs NP cell 5' (round 1659, MixLB route (g3), step 10): the
  deterministic form of Grolmusz–Tardos Theorem 3.13 for fan-in-2 AND gates under the MOD_m bottoms. A mixed
  MOD_p / bounded AND / NOT circuit (l layers) over S bottom gates h_u((Σ_{(a,b) in P_u} x_a x_b + b_u · x) mod m)
  computing MOD_r on N inputs, with totP = Σ_u |P_u| AND_2 gates in all, satisfies (D - 1)^L TmB 1 >= D^L as soon as
  (Dg+1)^2 n0 + N + 2 totP <= N (Dg+1) for some Dg, where n0 = (m + r B'') p^j (gt313_det). The restriction set is an
  independent list of the related-pairs graph (AccGTTuran.turan_ind with the degree sum of AccGTPairCnt.sumD_adjQ),
  cut to length n0. Taking Dg about 4 totP / N this needs only n0 <~ N^2 / (16 totP), i.e. the circuit size is
  exponential in N^2 / totP. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTPairCnt
import lib.acc.AccUnitPick

namespace LibAccGTThm313
open LibMod LibAccGTClust LibAccGTMixH LibAccGTPairs LibAccGTPairCnt
open LibAccGreedyInd (indep)
open LibAccUnitPick (tk len_tk)

theorem mem_tk : ∀ (k : Nat) (I : List Nat) (w : Nat), w ∈ tk k I → w ∈ I
  | 0, _, _, h => nomatch h
  | _ + 1, [], _, h => nomatch h
  | k + 1, v :: I, w, h => by
    cases h with
    | head => exact List.Mem.head I
    | tail _ ht => exact List.Mem.tail v (mem_tk k I w ht)

theorem indep_tk (adj : Nat → Nat → Bool) : ∀ (k : Nat) (I : List Nat), indep adj I → indep adj (tk k I)
  | 0, _, _ => trivial
  | _ + 1, [], _ => trivial
  | k + 1, _ :: I, h => ⟨fun u hu => h.1 u (mem_tk k I u hu), indep_tk adj k I h.2⟩

theorem mem_rg : ∀ (N w : Nat), w ∈ rg N → w < N
  | 0, _, h => nomatch h
  | N + 1, w, h => by
    cases h with
    | head => exact Nat.lt_succ_self N
    | tail _ ht => exact Nat.lt_succ_of_lt (mem_rg N w ht)

theorem len_rg : ∀ N, (rg N).length = N
  | 0 => rfl
  | N + 1 => congrArg Nat.succ (len_rg N)

/-- the Turán step yields an independent list of the needed length. -/
theorem big_indep (P : Nat → List (Nat × Nat)) (S N n0 Dg : Nat)
    (hroom : (Dg + 1) * ((Dg + 1) * n0) + (N + 2 * totP P S) ≤ N * (Dg + 1)) :
    ∃ I : List Nat, (∀ v, v ∈ I → v < N) ∧ indep (adjQ P S) I ∧ n0 ≤ I.length := by
  obtain ⟨I, hI, hind, hlen⟩ := LibAccGTTuran.turan_ind (adjQ P S) (rg N) Dg
  refine ⟨I, fun v hv => mem_rg N v (hI v hv), hind, ?_⟩
  rw [len_rg] at hlen
  have hD := sumD_adjQ P S N
  cases Nat.lt_or_ge I.length n0 with
  | inr hg => exact hg
  | inl hl =>
    have h1 : (Dg + 1) * ((Dg + 1) * (I.length + 1)) ≤ (Dg + 1) * ((Dg + 1) * n0) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl)
    have h2 : (Dg + 1) * ((Dg + 1) * (I.length + 1)) = (Dg + 1) * ((Dg + 1) * I.length) + (Dg + 1) * (Dg + 1) := by
      rw [Nat.mul_succ, Nat.left_distrib]
    have hA : N * (Dg + 1) + (Dg + 1) * (Dg + 1) ≤
        (Dg + 1) * ((Dg + 1) * I.length) + (N + 2 * totP P S) + (Dg + 1) * (Dg + 1) :=
      Nat.add_le_add_right (Nat.le_trans hlen (Nat.add_le_add_left hD _)) _
    have e : (Dg + 1) * ((Dg + 1) * I.length) + (N + 2 * totP P S) + (Dg + 1) * (Dg + 1) =
        (Dg + 1) * ((Dg + 1) * (I.length + 1)) + (N + 2 * totP P S) := by
      rw [h2]
      generalize (Dg + 1) * ((Dg + 1) * I.length) = A
      generalize (Dg + 1) * (Dg + 1) = B
      generalize N + 2 * totP P S = C
      rw [Nat.add_assoc, Nat.add_comm C B, ← Nat.add_assoc]
    have h3 : N * (Dg + 1) + (Dg + 1) * (Dg + 1) ≤ N * (Dg + 1) :=
      Nat.le_trans hA (Nat.le_trans (Nat.le_of_eq e) (Nat.le_trans (Nat.add_le_add_right h1 _) hroom))
    have h4 : 0 < (Dg + 1) * (Dg + 1) := Nat.mul_pos (Nat.succ_pos Dg) (Nat.succ_pos Dg)
    exact absurd (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h4) h3) (Nat.lt_irrefl _)

/-- **Grolmusz–Tardos Theorem 3.13, deterministic, fan-in-2 ANDs under the MOD_m bottoms.** -/
theorem gt313_det (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (m : Nat) (hm : 1 ≤ m) (B'' j L r l : Nat)
    (hL : (k + 1) ^ j = L) (hr0 : 0 < r) (hr : md r (m * L) ≠ 0) (kind : Nat → Nat) (Sz : Nat → Nat)
    (cc : Nat → Nat → Nat) (ww : Nat → Nat → Nat → Nat) (dd : Nat → Nat) (σ : Nat → Nat → Nat → Nat)
    (N : Nat) (h : Nat → Nat → Bool) (P : Nat → List (Nat × Nat)) (b : Nat → Nat → Nat) (S Dg : Nat)
    (hP : ∀ u p, p ∈ P u → u < S ∧ p.1 ≠ p.2)
    (hroom : (Dg + 1) * ((Dg + 1) * ((m + r * B'') * L)) + (N + 2 * totP P S) ≤ N * (Dg + 1))
    (hB : m ^ tmB k kind dd 1 l * (m - 1) < m + r * B'')
    (hf : ∀ x : Nat → Bool, mixCB k kind Sz cc ww dd σ (qB m N h P b) l 0 x =
      Nat.beq (md r (linF (fun _ => 1) x N)) 0) :
    ¬ ((LibAccGTBlock.cB (m + r * B'') m - 1) ^ L * TmB k kind Sz dd 1 l < LibAccGTBlock.cB (m + r * B'') m ^ L) := by
  obtain ⟨I, hIN, hind, hlen⟩ := big_indep P S N ((m + r * B'') * L) Dg hroom
  exact pairs_exp k hk hp m hm B'' j L r l hL hr0 hr kind Sz cc ww dd σ N h P b S hP
    (tk ((m + r * B'') * L) I) (indep_tk (adjQ P S) _ I hind)
    (fun v hv => hIN v (mem_tk _ I v hv)) (len_tk _ I hlen) hB hf

end LibAccGTThm313

#print axioms LibAccGTThm313.mem_tk
#print axioms LibAccGTThm313.indep_tk
#print axioms LibAccGTThm313.mem_rg
#print axioms LibAccGTThm313.len_rg
#print axioms LibAccGTThm313.big_indep
#print axioms LibAccGTThm313.gt313_det
