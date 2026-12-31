/-
  lib/acc/AccGTPairs.lean — T46 shared library, P vs NP cell 5' (round 1657, MixLB route (g3), step 8): bottom gates
  MOD_m over fan-in-2 AND gates. Gate u computes h u ((Σ_{(a,b) in P u} x_a x_b + b_u · x) mod m) (qB). Two inputs are
  related if some gate u < S has the pair (a,b) or (b,a); adjQ adds the diagonal. On a restriction to an independent
  list I of adjQ (all other inputs 0), every product vanishes, so the restricted bottoms are linear MOD_m gates
  (pairs_lin) and have a uniform representation with 1 term over 1 form (pairs_rep). pairs_exp: a mixed circuit over
  such bottoms computing MOD_r on N inputs, with an independent list of (m + r B'') p^j inputs, satisfies
  (D - 1)^L TmB 1 >= D^L. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTComp
import lib.acc.AccGreedyInd
import lib.acc.AccEwSplit

namespace LibAccGTPairs
open LibMod LibAccGTClust LibAccGTGlue LibAccGTLayer LibAccGTMixH LibAccGTRestr LibAccGTComp
open LibAccGreedyInd (indep)
open LibAccEwSplit (or_true_l or_true_r)

def pS (x : Nat → Bool) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: P => bv (x p.1) * bv (x p.2) + pS x P

def qB (m N : Nat) (h : Nat → Nat → Bool) (P : Nat → List (Nat × Nat)) (b : Nat → Nat → Nat) (u : Nat)
    (x : Nat → Bool) : Bool :=
  h u (md m (pS x (P u) + linF (b u) x N))

def relL (u v : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | p :: P => (Nat.beq p.1 u && Nat.beq p.2 v) || relL u v P

def relS (P : Nat → List (Nat × Nat)) (u v : Nat) : Nat → Bool
  | 0 => false
  | S + 1 => relS P u v S || relL u v (P S)

def adjQ (P : Nat → List (Nat × Nat)) (S : Nat) (u v : Nat) : Bool :=
  Nat.beq u v || relS P u v S || relS P v u S

def nthD : List Nat → Nat → Nat
  | [], _ => 0
  | w :: _, 0 => w
  | _ :: I, i + 1 => nthD I i

theorem relL_of_mem (p : Nat × Nat) : ∀ P : List (Nat × Nat), p ∈ P → relL p.1 p.2 P = true
  | [], h => nomatch h
  | q :: P, h => by
    show ((Nat.beq q.1 p.1 && Nat.beq q.2 p.2) || relL p.1 p.2 P) = true
    cases h with
    | head => rw [LibMod.beq_self, LibMod.beq_self]; rfl
    | tail _ ht => exact or_true_r _ _ (relL_of_mem p P ht)

theorem relS_of (P : Nat → List (Nat × Nat)) (u v j : Nat) (hj : relL u v (P j) = true) : ∀ S, j < S → relS P u v S = true
  | 0, h => absurd h (Nat.not_lt_zero j)
  | S + 1, h => by
    show (relS P u v S || relL u v (P S)) = true
    cases LibAccGTExp.ltCases j S with
    | inl hl => exact or_true_l _ _ (relS_of P u v j hj S hl)
    | inr hg =>
      have e : j = S := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      subst e
      exact or_true_r _ _ hj

theorem xr_true (idx : Nat → Nat) (y : Nat → Bool) (u : Nat) : ∀ n, xr idx n y u = true → ∃ i, i < n ∧ idx i = u
  | 0, h => Bool.noConfusion h
  | n + 1, h => by
    cases hb : Nat.beq u (idx n) with
    | true => exact ⟨n, Nat.lt_succ_self n, (Nat.eq_of_beq_eq_true hb).symm⟩
    | false =>
      have h' : xr idx n y u = true := by
        have e : xr idx (n + 1) y u = xr idx n y u := by
          show cond (Nat.beq u (idx n)) (y n) (xr idx n y u) = _
          rw [hb]; rfl
        rw [← e]; exact h
      obtain ⟨i, hi, e⟩ := xr_true idx y u n h'
      exact ⟨i, Nat.lt_succ_of_lt hi, e⟩

theorem nthD_mem : ∀ (I : List Nat) (i : Nat), i < I.length → nthD I i ∈ I
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.Mem.head _
  | w :: I, i + 1, h => List.Mem.tail w (nthD_mem I i (Nat.lt_of_succ_lt_succ h))

/-- in an independent list of a reflexive symmetric graph, adjacent members are equal. -/
theorem indep_eq (adj : Nat → Nat → Bool) (hs : ∀ a b, adj a b = adj b a) :
    ∀ (I : List Nat) (u v : Nat), indep adj I → u ∈ I → v ∈ I → adj u v = true → u = v
  | [], _, _, _, hu, _, _ => nomatch hu
  | w :: I, u, v, hI, hu, hv, ha => by
    cases hu with
    | head =>
      cases hv with
      | head => rfl
      | tail _ hv' => rw [hI.1 v hv'] at ha; exact Bool.noConfusion ha
    | tail _ hu' =>
      cases hv with
      | head => rw [hs, hI.1 u hu'] at ha; exact Bool.noConfusion ha
      | tail _ hv' => exact indep_eq adj hs I u v hI.2 hu' hv' ha

theorem nthD_inj (adj : Nat → Nat → Bool) (hr : ∀ a, adj a a = true) :
    ∀ (I : List Nat) (i j : Nat), indep adj I → i < I.length → j < I.length → nthD I i = nthD I j → i = j
  | [], _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, 0, _, _, _, _ => rfl
  | w :: I, 0, j + 1, hI, _, hj, e => by
    have hm := nthD_mem I j (Nat.lt_of_succ_lt_succ hj)
    have h0 := hI.1 (nthD I j) hm
    have e' : w = nthD I j := e
    rw [← e', hr w] at h0
    exact Bool.noConfusion h0
  | w :: I, i + 1, 0, hI, hi, _, e => by
    have hm := nthD_mem I i (Nat.lt_of_succ_lt_succ hi)
    have h0 := hI.1 (nthD I i) hm
    have e' : nthD I i = w := e
    rw [e', hr w] at h0
    exact Bool.noConfusion h0
  | _ :: I, i + 1, j + 1, hI, hi, hj, e =>
    congrArg Nat.succ (nthD_inj adj hr I i j hI.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) e)

theorem adjQ_refl (P : Nat → List (Nat × Nat)) (S a : Nat) : adjQ P S a a = true := by
  show ((Nat.beq a a || relS P a a S) || relS P a a S) = true
  rw [LibMod.beq_self]; rfl

theorem adjQ_symm (P : Nat → List (Nat × Nat)) (S a b : Nat) : adjQ P S a b = adjQ P S b a := by
  show ((Nat.beq a b || relS P a b S) || relS P b a S) = ((Nat.beq b a || relS P b a S) || relS P a b S)
  cases hab : Nat.beq a b with
  | true =>
    rw [Nat.eq_of_beq_eq_true hab, LibMod.beq_self]
  | false =>
    have hba : Nat.beq b a = false := by
      cases h2 : Nat.beq b a with
      | false => rfl
      | true => rw [Nat.eq_of_beq_eq_true h2, LibMod.beq_self] at hab; exact Bool.noConfusion hab
    rw [hba]
    cases relS P a b S <;> cases relS P b a S <;> rfl

theorem pS_zero (x : Nat → Bool) : ∀ P : List (Nat × Nat), (∀ p, p ∈ P → x p.1 = false ∨ x p.2 = false) → pS x P = 0
  | [], _ => rfl
  | p :: P, h => by
    show bv (x p.1) * bv (x p.2) + pS x P = 0
    rw [pS_zero x P (fun q hq => h q (List.Mem.tail p hq))]
    cases h p (List.Mem.head P) with
    | inl h1 => rw [h1]; show 0 * bv (x p.2) + 0 = 0; rw [Nat.zero_mul]
    | inr h2 => rw [h2]; show bv (x p.1) * 0 + 0 = 0; rw [Nat.mul_zero]

/-- **on an independent restriction, the bottoms are linear.** -/
theorem pairs_lin (m N : Nat) (h : Nat → Nat → Bool) (P : Nat → List (Nat × Nat)) (b : Nat → Nat → Nat) (S : Nat)
    (hP : ∀ u p, p ∈ P u → u < S ∧ p.1 ≠ p.2) (I : List Nat) (hI : indep (adjQ P S) I) (hIN : ∀ v, v ∈ I → v < N)
    (u : Nat) (y : Nat → Bool) :
    qB m N h P b u (xr (nthD I) I.length y) = h u (md m (linF (fun i => b u (nthD I i)) y I.length)) := by
  have hinj : ∀ i j, i < I.length → j < I.length → nthD I i = nthD I j → i = j :=
    fun i j hi hj e => nthD_inj (adjQ P S) (adjQ_refl P S) I i j hI hi hj e
  have hN : ∀ i, i < I.length → nthD I i < N := fun i hi => hIN _ (nthD_mem I i hi)
  have hz : pS (xr (nthD I) I.length y) (P u) = 0 := by
    apply pS_zero
    intro p hp
    cases h1 : xr (nthD I) I.length y p.1 with
    | false => exact Or.inl rfl
    | true =>
      cases h2 : xr (nthD I) I.length y p.2 with
      | false => exact Or.inr rfl
      | true =>
        obtain ⟨i1, hi1, e1⟩ := xr_true (nthD I) y p.1 I.length h1
        obtain ⟨i2, hi2, e2⟩ := xr_true (nthD I) y p.2 I.length h2
        have hm1 : p.1 ∈ I := e1 ▸ nthD_mem I i1 hi1
        have hm2 : p.2 ∈ I := e2 ▸ nthD_mem I i2 hi2
        have ha : adjQ P S p.1 p.2 = true := by
          show ((Nat.beq p.1 p.2 || relS P p.1 p.2 S) || relS P p.2 p.1 S) = true
          rw [relS_of P p.1 p.2 u (relL_of_mem p (P u) hp) S (hP u p hp).1]
          cases Nat.beq p.1 p.2 <;> rfl
        exact absurd (indep_eq (adjQ P S) (adjQ_symm P S) I p.1 p.2 hI hm1 hm2 ha) (hP u p hp).2
  show h u (md m (pS (xr (nthD I) I.length y) (P u) + linF (b u) (xr (nthD I) I.length y) N)) = _
  rw [hz, Nat.zero_add, linF_xr (b u) (nthD I) y N I.length hinj hN]

/-- **uniform representation of the restricted bottoms (1 term, 1 form).** -/
theorem pairs_rep (k m N : Nat) (h : Nat → Nat → Bool) (P : Nat → List (Nat × Nat)) (b : Nat → Nat → Nat) (S : Nat)
    (hP : ∀ u p, p ∈ P u → u < S ∧ p.1 ≠ p.2) (I : List Nat) (hI : indep (adjQ P S) I) (hIN : ∀ v, v ∈ I → v < N) :
    RepU k m I.length 1 1 (fun u y => qB m N h P b u (xr (nthD I) I.length y)) :=
  LibAccGTMixD.repU_congr k m I.length 1 1 _ _ (fun u y => pairs_lin m N h P b S hP I hI hIN u y)
    (LibAccGTDepth.bottom_rep k m I.length h (fun u i => b u (nthD I i)))

/-- **mixed circuits over MOD_m-of-AND_2 bottoms with a large independent set need exponentially many terms.** -/
theorem pairs_exp (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (m : Nat) (hm : 1 ≤ m) (B'' j L r l : Nat)
    (hL : (k + 1) ^ j = L) (hr0 : 0 < r) (hr : md r (m * L) ≠ 0) (kind : Nat → Nat) (Sz : Nat → Nat)
    (cc : Nat → Nat → Nat) (ww : Nat → Nat → Nat → Nat) (dd : Nat → Nat) (σ : Nat → Nat → Nat → Nat)
    (N : Nat) (h : Nat → Nat → Bool) (P : Nat → List (Nat × Nat)) (b : Nat → Nat → Nat) (S : Nat)
    (hP : ∀ u p, p ∈ P u → u < S ∧ p.1 ≠ p.2) (I : List Nat) (hI : indep (adjQ P S) I) (hIN : ∀ v, v ∈ I → v < N)
    (hlen : I.length = (m + r * B'') * L)
    (hB : m ^ tmB k kind dd 1 l * (m - 1) < m + r * B'')
    (hf : ∀ x : Nat → Bool, mixCB k kind Sz cc ww dd σ (qB m N h P b) l 0 x =
      Nat.beq (md r (linF (fun _ => 1) x N)) 0) :
    ¬ ((LibAccGTBlock.cB (m + r * B'') m - 1) ^ L * TmB k kind Sz dd 1 l < LibAccGTBlock.cB (m + r * B'') m ^ L) := by
  have hinj : ∀ i j, i < (m + r * B'') * L → j < (m + r * B'') * L → nthD I i = nthD I j → i = j := by
    rw [← hlen]
    exact fun i j hi hj e => nthD_inj (adjQ P S) (adjQ_refl P S) I i j hI hi hj e
  have hN : ∀ i, i < (m + r * B'') * L → nthD I i < N := by
    rw [← hlen]
    exact fun i hi => hIN _ (nthD_mem I i hi)
  have hrep := pairs_rep k m N h P b S hP I hI hIN
  rw [hlen] at hrep
  exact full_exp k hk hp m hm B'' j L r l hL hr0 hr kind Sz cc ww dd σ N (qB m N h P b) 1 1 (nthD I) hinj hN hrep hB hf

end LibAccGTPairs

#print axioms LibAccGTPairs.relL_of_mem
#print axioms LibAccGTPairs.relS_of
#print axioms LibAccGTPairs.xr_true
#print axioms LibAccGTPairs.nthD_mem
#print axioms LibAccGTPairs.indep_eq
#print axioms LibAccGTPairs.nthD_inj
#print axioms LibAccGTPairs.adjQ_refl
#print axioms LibAccGTPairs.adjQ_symm
#print axioms LibAccGTPairs.pS_zero
#print axioms LibAccGTPairs.pairs_lin
#print axioms LibAccGTPairs.pairs_rep
#print axioms LibAccGTPairs.pairs_exp
