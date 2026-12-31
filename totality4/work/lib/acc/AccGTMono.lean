/-
  lib/acc/AccGTMono.lean — T46 shared library, P vs NP cell 5' (round 1660, MixLB route (g3) / (h1)+(h3)): bottom
  MOD_m gates over AND gates of any fan-in. A monomial is (a, b, rest) with a ≠ b; its value is x_a x_b Π_{c in rest} x_c.
  Gate u computes h u ((Σ_{M in Mo u} value M + b_u · x) mod m) (mB); fan-in-1 ANDs go into the linear part. Only the
  pair (a, b) of each monomial enters the related-pairs graph (pairsOf), so on a restriction to an independent list
  every monomial vanishes and the bottoms are linear (mono_lin, mono_rep). gt313_mono: a mixed MOD_p / bounded AND /
  NOT circuit over such bottoms, with A = Σ_u |Mo u| AND gates of fan-in >= 2 under the MOD_m gates, computing MOD_r
  on N inputs, has (D - 1)^L TmB 1 >= D^L whenever (Dg+1)^2 n0 + N + 2 A <= N (Dg+1), n0 = (m + r B'') p^j: size
  exponential in N^2 / A, for unbounded fan-in ANDs. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTThm313

namespace LibAccGTMono
open LibMod LibAccGTClust LibAccGTMixH LibAccGTRestr LibAccGTComp LibAccGTPairs LibAccGTPairCnt LibAccGTThm313
open LibAccGreedyInd (indep)
open LibAccUnitPick (tk len_tk)

def prodL (x : Nat → Bool) : List Nat → Nat
  | [] => 1
  | c :: l => bv (x c) * prodL x l

def mS (x : Nat → Bool) : List (Nat × Nat × List Nat) → Nat
  | [] => 0
  | M :: Mo => bv (x M.1) * bv (x M.2.1) * prodL x M.2.2 + mS x Mo

def pairsOf : List (Nat × Nat × List Nat) → List (Nat × Nat)
  | [] => []
  | M :: Mo => (M.1, M.2.1) :: pairsOf Mo

def mB (m N : Nat) (h : Nat → Nat → Bool) (Mo : Nat → List (Nat × Nat × List Nat)) (b : Nat → Nat → Nat) (u : Nat)
    (x : Nat → Bool) : Bool :=
  h u (md m (mS x (Mo u) + linF (b u) x N))

theorem pairsOf_mem (M : Nat × Nat × List Nat) : ∀ Mo : List (Nat × Nat × List Nat), M ∈ Mo → (M.1, M.2.1) ∈ pairsOf Mo
  | [], h => nomatch h
  | _ :: Mo, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ ht => exact List.Mem.tail _ (pairsOf_mem M Mo ht)

theorem pairsOf_mem' (p : Nat × Nat) : ∀ Mo : List (Nat × Nat × List Nat), p ∈ pairsOf Mo →
    ∃ M, M ∈ Mo ∧ p = (M.1, M.2.1)
  | [], h => nomatch h
  | M :: Mo, h => by
    cases h with
    | head => exact ⟨M, List.Mem.head Mo, rfl⟩
    | tail _ ht =>
      obtain ⟨M', hM', e⟩ := pairsOf_mem' p Mo ht
      exact ⟨M', List.Mem.tail M hM', e⟩

theorem pairsOf_len : ∀ Mo : List (Nat × Nat × List Nat), (pairsOf Mo).length = Mo.length
  | [] => rfl
  | _ :: Mo => congrArg Nat.succ (pairsOf_len Mo)

theorem mS_zero (x : Nat → Bool) : ∀ Mo : List (Nat × Nat × List Nat),
    (∀ M, M ∈ Mo → x M.1 = false ∨ x M.2.1 = false) → mS x Mo = 0
  | [], _ => rfl
  | M :: Mo, h => by
    show bv (x M.1) * bv (x M.2.1) * prodL x M.2.2 + mS x Mo = 0
    rw [mS_zero x Mo (fun M' hM' => h M' (List.Mem.tail M hM'))]
    cases h M (List.Mem.head Mo) with
    | inl h1 => rw [h1]; show 0 * bv (x M.2.1) * prodL x M.2.2 + 0 = 0; rw [Nat.zero_mul, Nat.zero_mul]
    | inr h2 => rw [h2]; show bv (x M.1) * 0 * prodL x M.2.2 + 0 = 0; rw [Nat.mul_zero, Nat.zero_mul]

/-- **on an independent restriction, AND-of-any-fan-in bottoms are linear.** -/
theorem mono_lin (m N : Nat) (h : Nat → Nat → Bool) (Mo : Nat → List (Nat × Nat × List Nat)) (b : Nat → Nat → Nat)
    (S : Nat) (hM : ∀ u M, M ∈ Mo u → u < S ∧ M.1 ≠ M.2.1) (I : List Nat)
    (hI : indep (adjQ (fun u => pairsOf (Mo u)) S) I) (hIN : ∀ v, v ∈ I → v < N) (u : Nat) (y : Nat → Bool) :
    mB m N h Mo b u (xr (nthD I) I.length y) = h u (md m (linF (fun i => b u (nthD I i)) y I.length)) := by
  have hP : ∀ u p, p ∈ (fun u => pairsOf (Mo u)) u → u < S ∧ p.1 ≠ p.2 := by
    intro u p hp
    obtain ⟨M, hM', e⟩ := pairsOf_mem' p (Mo u) hp
    rw [e]
    exact hM u M hM'
  have key := pairs_lin m N h (fun u => pairsOf (Mo u)) b S hP I hI hIN u y
  have hz : mS (xr (nthD I) I.length y) (Mo u) = 0 := by
    apply mS_zero
    intro M hM'
    have hp := pairsOf_mem M (Mo u) hM'
    cases h1 : xr (nthD I) I.length y M.1 with
    | false => exact Or.inl rfl
    | true =>
      cases h2 : xr (nthD I) I.length y M.2.1 with
      | false => exact Or.inr rfl
      | true =>
        obtain ⟨i1, hi1, e1⟩ := xr_true (nthD I) y M.1 I.length h1
        obtain ⟨i2, hi2, e2⟩ := xr_true (nthD I) y M.2.1 I.length h2
        have hm1 : M.1 ∈ I := e1 ▸ nthD_mem I i1 hi1
        have hm2 : M.2.1 ∈ I := e2 ▸ nthD_mem I i2 hi2
        have ha : adjQ (fun u => pairsOf (Mo u)) S M.1 M.2.1 = true := by
          show ((Nat.beq M.1 M.2.1 || relS (fun u => pairsOf (Mo u)) M.1 M.2.1 S) ||
            relS (fun u => pairsOf (Mo u)) M.2.1 M.1 S) = true
          rw [relS_of (fun u => pairsOf (Mo u)) M.1 M.2.1 u (relL_of_mem (M.1, M.2.1) (pairsOf (Mo u)) hp) S (hM u M hM').1]
          cases Nat.beq M.1 M.2.1 <;> rfl
        exact absurd (indep_eq _ (adjQ_symm _ S) I M.1 M.2.1 hI hm1 hm2 ha) (hM u M hM').2
  show h u (md m (mS (xr (nthD I) I.length y) (Mo u) + linF (b u) (xr (nthD I) I.length y) N)) = _
  rw [hz, Nat.zero_add]
  have hinj : ∀ i j, i < I.length → j < I.length → nthD I i = nthD I j → i = j :=
    fun i j hi hj e => nthD_inj _ (adjQ_refl _ S) I i j hI hi hj e
  rw [linF_xr (b u) (nthD I) y N I.length hinj (fun i hi => hIN _ (nthD_mem I i hi))]

theorem mono_rep (k m N : Nat) (h : Nat → Nat → Bool) (Mo : Nat → List (Nat × Nat × List Nat)) (b : Nat → Nat → Nat)
    (S : Nat) (hM : ∀ u M, M ∈ Mo u → u < S ∧ M.1 ≠ M.2.1) (I : List Nat)
    (hI : indep (adjQ (fun u => pairsOf (Mo u)) S) I) (hIN : ∀ v, v ∈ I → v < N) :
    LibAccGTLayer.RepU k m I.length 1 1 (fun u y => mB m N h Mo b u (xr (nthD I) I.length y)) :=
  LibAccGTMixD.repU_congr k m I.length 1 1 _ _ (fun u y => mono_lin m N h Mo b S hM I hI hIN u y)
    (LibAccGTDepth.bottom_rep k m I.length h (fun u i => b u (nthD I i)))

/-- **Grolmusz–Tardos Theorem 3.13, deterministic, AND gates of any fan-in under the MOD_m bottoms.** -/
theorem gt313_mono (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (m : Nat) (hm : 1 ≤ m) (B'' j L r l : Nat)
    (hL : (k + 1) ^ j = L) (hr0 : 0 < r) (hr : md r (m * L) ≠ 0) (kind : Nat → Nat) (Sz : Nat → Nat)
    (cc : Nat → Nat → Nat) (ww : Nat → Nat → Nat → Nat) (dd : Nat → Nat) (σ : Nat → Nat → Nat → Nat)
    (N : Nat) (h : Nat → Nat → Bool) (Mo : Nat → List (Nat × Nat × List Nat)) (b : Nat → Nat → Nat) (S Dg : Nat)
    (hM : ∀ u M, M ∈ Mo u → u < S ∧ M.1 ≠ M.2.1)
    (hroom : (Dg + 1) * ((Dg + 1) * ((m + r * B'') * L)) + (N + 2 * sJ (fun u => (Mo u).length) S) ≤ N * (Dg + 1))
    (hB : m ^ tmB k kind dd 1 l * (m - 1) < m + r * B'')
    (hf : ∀ x : Nat → Bool, mixCB k kind Sz cc ww dd σ (mB m N h Mo b) l 0 x =
      Nat.beq (md r (linF (fun _ => 1) x N)) 0) :
    ¬ ((LibAccGTBlock.cB (m + r * B'') m - 1) ^ L * TmB k kind Sz dd 1 l < LibAccGTBlock.cB (m + r * B'') m ^ L) := by
  have et : totP (fun u => pairsOf (Mo u)) S = sJ (fun u => (Mo u).length) S :=
    LibAccGTPairCnt.relS_sum.sJ_congr _ _ (fun u => pairsOf_len (Mo u)) S
  rw [← et] at hroom
  obtain ⟨I, hIN, hind, hlen⟩ := big_indep (fun u => pairsOf (Mo u)) S N ((m + r * B'') * L) Dg hroom
  have hI' := indep_tk (adjQ (fun u => pairsOf (Mo u)) S) ((m + r * B'') * L) I hind
  have hIN' : ∀ v, v ∈ tk ((m + r * B'') * L) I → v < N := fun v hv => hIN v (mem_tk _ I v hv)
  have hl' := len_tk ((m + r * B'') * L) I hlen
  have hinj : ∀ i j, i < (m + r * B'') * L → j < (m + r * B'') * L →
      nthD (tk ((m + r * B'') * L) I) i = nthD (tk ((m + r * B'') * L) I) j → i = j :=
    fun i j hi hj e => nthD_inj _ (adjQ_refl _ S) _ i j hI' (Nat.lt_of_lt_of_le hi (Nat.le_of_eq hl'.symm))
      (Nat.lt_of_lt_of_le hj (Nat.le_of_eq hl'.symm)) e
  have hN : ∀ i, i < (m + r * B'') * L → nthD (tk ((m + r * B'') * L) I) i < N :=
    fun i hi => hIN' _ (nthD_mem _ i (Nat.lt_of_lt_of_le hi (Nat.le_of_eq hl'.symm)))
  have hrep := mono_rep k m N h Mo b S hM _ hI' hIN'
  rw [hl'] at hrep
  exact full_exp k hk hp m hm B'' j L r l hL hr0 hr kind Sz cc ww dd σ N (mB m N h Mo b) 1 1 _ hinj hN hrep hB hf

end LibAccGTMono

#print axioms LibAccGTMono.pairsOf_mem
#print axioms LibAccGTMono.pairsOf_mem'
#print axioms LibAccGTMono.pairsOf_len
#print axioms LibAccGTMono.mS_zero
#print axioms LibAccGTMono.mono_lin
#print axioms LibAccGTMono.mono_rep
#print axioms LibAccGTMono.gt313_mono
