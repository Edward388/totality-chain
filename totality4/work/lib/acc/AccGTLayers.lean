/-
  lib/acc/AccGTLayers.lean — T46 shared library, P vs NP cell 5' (round 1664, MixLB route (g1), step 4): layered circuits
  with any layer operators that are local (commute with input maps) and keep a uniform mod-p representation with
  given term and form bounds (iterC, iter_rep, iter_comp, iter_exp). The four layer kinds are instances: MOD_p gates
  (opMod), AND gates (opAnd), NOT gates (opNot), and MOD_{p^e} gates (opPa: U gates, the index clamped to U, through
  AccGTModPaRep.modpa_rep). gt313_iter: Grolmusz-Tardos Theorem 3.13 (deterministic) for such circuits over MOD_m
  gates on AND gates of any fan-in: with A AND gates of fan-in >= 2 at the bottom and (Dg+1)^2 n0 + N + 2A <= N (Dg+1),
  n0 = (m + r B'') p^j, a circuit computing MOD_r on N inputs has (D-1)^L T >= D^L, where T is the term bound of the
  top. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTModPaRep

namespace LibAccGTLayers
open LibMod LibAccGTClust LibAccGTGlue LibAccGTLayer LibAccGTAnd LibAccGTMixD LibAccGTMixH LibAccGTRestr
open LibAccGTComp LibAccGTPairs LibAccGTPairCnt LibAccGTThm313 LibAccGTMono LibAccGTSubs LibAccGTModPa
open LibAccGTModPaRep LibAccLucasB
open LibAccCoverB (sumN sum_congr)
open LibAccGreedyInd (indep)
open LibAccUnitPick (tk len_tk)

abbrev Fam := Nat → (Nat → Bool) → Bool

def iterC (Op : Nat → Fam → Fam) (B : Fam) : Nat → Fam
  | 0 => B
  | l + 1 => Op l (iterC Op B l)

def iterT (f : Nat → Nat → Nat) (T0 : Nat) : Nat → Nat
  | 0 => T0
  | l + 1 => f l (iterT f T0 l)

def Local (Op : Nat → Fam → Fam) : Prop :=
  ∀ l (G G' : Fam) (φ : (Nat → Bool) → Nat → Bool), (∀ j y, G' j y = G j (φ y)) → ∀ u y, Op l G' u y = Op l G u (φ y)

def Pres (k m N : Nat) (Op : Nat → Fam → Fam) (fT ft : Nat → Nat → Nat) : Prop :=
  ∀ l T t (G : Fam), RepU k m N T t G → RepU k m N (fT l T) (ft l t) (Op l G)

theorem iter_rep (k m N : Nat) (Op : Nat → Fam → Fam) (fT ft : Nat → Nat → Nat) (hP : Pres k m N Op fT ft)
    (B : Fam) (T0 t0 : Nat) (hB : RepU k m N T0 t0 B) :
    ∀ l, RepU k m N (iterT fT T0 l) (iterT ft t0 l) (iterC Op B l)
  | 0 => hB
  | l + 1 => hP l _ _ _ (iter_rep k m N Op fT ft hP B T0 t0 hB l)

theorem iter_comp (Op : Nat → Fam → Fam) (hL : Local Op) (B : Fam) (φ : (Nat → Bool) → Nat → Bool) :
    ∀ l u y, iterC Op (fun j y' => B j (φ y')) l u y = iterC Op B l u (φ y)
  | 0, _, _ => rfl
  | l + 1, u, y => by
    show Op l (iterC Op (fun j y' => B j (φ y')) l) u y = Op l (iterC Op B l) u (φ y)
    exact hL l _ _ φ (iter_comp Op hL B φ l) u y

theorem iter_exp (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (m : Nat) (hm : 1 ≤ m) (B'' j L r : Nat)
    (hL : (k + 1) ^ j = L) (hr0 : 0 < r) (hr : md r (m * L) ≠ 0) (G : Fam) (T t : Nat)
    (hG : RepU k m ((m + r * B'') * L) T t G) (hB : m ^ t * (m - 1) < m + r * B'')
    (hf : ∀ x : Nat → Bool, G 0 x = Nat.beq (md r (linF (fun _ => 1) x ((m + r * B'') * L))) 0) :
    ¬ ((LibAccGTBlock.cB (m + r * B'') m - 1) ^ L * T < LibAccGTBlock.cB (m + r * B'') m ^ L) := by
  obtain ⟨g, a, K, hg⟩ := hG
  refine LibAccGTSym.modr_size_exp k hp hk m hm t T B'' j L r hL hr0 hr hB (a 0) (g 0) (K 0) (fun x => ?_)
  rw [← hg 0 x, hf x, bv_cast]
  rfl

theorem iter_restr (Op : Nat → Fam → Fam) (hL : Local Op) (B : Fam) (l r N n : Nat) (idx : Nat → Nat)
    (hi : ∀ i j, i < n → j < n → idx i = idx j → i = j) (hN : ∀ i, i < n → idx i < N)
    (hf : ∀ x : Nat → Bool, iterC Op B l 0 x = Nat.beq (md r (linF (fun _ => 1) x N)) 0) :
    ∀ y : Nat → Bool, iterC Op (fun j y' => B j (xr idx n y')) l 0 y = Nat.beq (md r (linF (fun _ => 1) y n)) 0 := by
  intro y
  rw [iter_comp Op hL B (xr idx n) l 0 y, hf (xr idx n y), cnt_xr idx y N n hi hN]

/-- clamp a gate index to U gates. -/
def cl (U u : Nat) : Nat := cond (Nat.ble (u + 1) U) u 0

theorem cl_lt (U : Nat) (hU : 1 ≤ U) (u : Nat) : cl U u < U := by
  show cond (Nat.ble (u + 1) U) u 0 < U
  cases h : Nat.ble (u + 1) U with
  | true => exact Nat.le_of_ble_eq_true h
  | false => exact hU

theorem repU_clamp (k m N T t U : Nat) (hU : 1 ≤ U) (G : Fam) (h : RepF k m N T t U G) :
    RepU k m N T t (fun u x => G (cl U u) x) :=
  match h with
  | ⟨g, a, K, hg⟩ => ⟨fun u => g (cl U u), fun u => a (cl U u), fun u x => K (cl U u) x,
      fun u x => hg (cl U u) (cl_lt U hU u) x⟩

theorem sumG_congrI (g g' : Nat → List Nat → Int) (a : Nat → Nat → Nat) (m N t : Nat) (x : Nat → Bool) :
    ∀ n, (∀ i l, i < n → g' i l = g i l) → sumG g' a m N t x n = sumG g a m N t x n
  | 0, _ => rfl
  | n + 1, h => by
    show sumG g' a m N t x n + g' n (resL a m N t n x t) = sumG g a m N t x n + g n (resL a m N t n x t)
    rw [sumG_congrI g g' a m N t x n (fun i l hi => h i l (Nat.lt_succ_of_lt hi)), h n _ (Nat.lt_succ_self n)]

/-- one more (zero) term. -/
theorem repU_succ (k m N T t : Nat) (G : Fam) (h : RepU k m N T t G) : RepU k m N (T + 1) t G := by
  obtain ⟨g, a, K, hg⟩ := h
  refine ⟨fun j i => cond (Nat.beq i T) (fun _ => 0) (g j i), a, K, fun j x => ?_⟩
  show _ = sumG (fun i => cond (Nat.beq i T) (fun _ => 0) (g j i)) (a j) m N t x T +
    cond (Nat.beq T T) (fun _ => (0 : Int)) (g j T) (resL (a j) m N t T x t) + _
  rw [sumG_congrI (g j) _ (a j) m N t x T (fun i l hi => by rw [LibMobius.beq_ne (Nat.ne_of_lt hi)]; rfl),
    LibMod.beq_self]
  show _ = sumG (g j) (a j) m N t x T + 0 + _
  rw [Int.add_zero]
  exact hg j x

/-- MOD_{p^e} gates, U of them. -/
def paG (k e S U : Nat) (c : Nat → Nat) (w : Nat → Nat → Nat) (G : Fam) : Fam :=
  fun u x => modpaG k e S c w G (cl U u) x

/-- the layer operator by kind: 0 MOD_p, 1 AND, 2 MOD_{p^e}, else NOT. -/
def opK (k : Nat) (kind Sz : Nat → Nat) (cc : Nat → Nat → Nat) (ww : Nat → Nat → Nat → Nat) (dd : Nat → Nat)
    (σ : Nat → Nat → Nat → Nat) (ee UU : Nat → Nat) (l : Nat) (G : Fam) : Fam :=
  fun u x => cond (Nat.beq (kind l) 0) (layF k (Sz l) (cc l) (ww l) G u x)
    (cond (Nat.beq (kind l) 1) (andG (dd l) (σ l) G u x)
      (cond (Nat.beq (kind l) 2) (paG k (ee l) (Sz l) (UU l) (cc l) (ww l) G u x) (notG G u x)))

def fTK (k : Nat) (kind Sz dd ee UU MM DD : Nat → Nat) (l T : Nat) : Nat :=
  cond (Nat.beq (kind l) 0) ((T * Sz l + 1) ^ k + 1)
    (cond (Nat.beq (kind l) 1) (T ^ dd l)
      (cond (Nat.beq (kind l) 2) (((((T + 1) ^ DD l * (MM l * (ee l * UU l)) + 1) ^ k + 1) ^ ee l)) (T + 1)))

def ftK (k : Nat) (kind dd ee DD : Nat → Nat) (l t : Nat) : Nat :=
  cond (Nat.beq (kind l) 0) (k * t)
    (cond (Nat.beq (kind l) 1) (dd l * t) (cond (Nat.beq (kind l) 2) (ee l * (k * (DD l * t))) t))

theorem opK_local (k : Nat) (kind Sz : Nat → Nat) (cc : Nat → Nat → Nat) (ww : Nat → Nat → Nat → Nat)
    (dd : Nat → Nat) (σ : Nat → Nat → Nat → Nat) (ee UU : Nat → Nat) : Local (opK k kind Sz cc ww dd σ ee UU) := by
  intro l G G' φ hG u y
  have eL : ∀ (P : Nat) (c : Nat → Nat) (w : Nat → Nat → Nat) (v : Nat),
      md P (c v + sumN (fun j => w v j * bv (G' j y)) (Sz l)) = md P (c v + sumN (fun j => w v j * bv (G j (φ y))) (Sz l)) :=
    fun P c w v => by rw [sum_congr _ _ (Sz l) (fun j _ => by rw [hG j y])]
  show cond (Nat.beq (kind l) 0) (Nat.beq (md (k + 1) (cc l u + sumN (fun j => ww l u j * bv (G' j y)) (Sz l))) 0)
      (cond (Nat.beq (kind l) 1) (andL (dd l) (fun q => G' (σ l u q) y))
        (cond (Nat.beq (kind l) 2) (Nat.beq (md (pp (k + 1) (ee l)) (cc l (cl (UU l) u) +
          sumN (fun j => ww l (cl (UU l) u) j * bv (G' j y)) (Sz l))) 0) (!(G' u y)))) =
    cond (Nat.beq (kind l) 0) (Nat.beq (md (k + 1) (cc l u + sumN (fun j => ww l u j * bv (G j (φ y))) (Sz l))) 0)
      (cond (Nat.beq (kind l) 1) (andL (dd l) (fun q => G (σ l u q) (φ y)))
        (cond (Nat.beq (kind l) 2) (Nat.beq (md (pp (k + 1) (ee l)) (cc l (cl (UU l) u) +
          sumN (fun j => ww l (cl (UU l) u) j * bv (G j (φ y))) (Sz l))) 0) (!(G u (φ y)))))
  rw [eL (k + 1) (cc l) (ww l) u, eL (pp (k + 1) (ee l)) (cc l) (ww l) (cl (UU l) u), hG u y,
    LibAccGTComp.andL_congr (dd l) _ _ (fun q _ => hG (σ l u q) y)]

theorem opK_pres (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (m N : Nat) (kind Sz : Nat → Nat)
    (cc : Nat → Nat → Nat) (ww : Nat → Nat → Nat → Nat) (dd : Nat → Nat) (σ : Nat → Nat → Nat → Nat)
    (ee UU MM DD : Nat → Nat)
    (h2 : ∀ l, Nat.beq (kind l) 2 = true → 1 ≤ UU l ∧
      (∀ u, u < UU l → ∀ i, i < ee l → lenS (subs (wiresN (Sz l) (cc l u) (ww l u) (Sz l)) (pp (k + 1) i)) ≤ MM l) ∧
      (∀ i, i < ee l → pp (k + 1) i ≤ DD l)) :
    Pres k m N (opK k kind Sz cc ww dd σ ee UU) (fTK k kind Sz dd ee UU MM DD) (ftK k kind dd ee DD) := by
  intro l T t G hG
  cases h0 : Nat.beq (kind l) 0 with
  | true =>
    have r := layer_rep k hk hp m N T t (Sz l) (cc l) (ww l) G (repU_repF k m N T t (Sz l) G hG)
    exact repU_congr k m N _ _ _ _ (fun u x => by show cond (Nat.beq (kind l) 0) _ _ = _; rw [h0])
      (by show RepU k m N (cond (Nat.beq (kind l) 0) _ _) (cond (Nat.beq (kind l) 0) _ _) _; rw [h0]; exact r)
  | false =>
    cases h1 : Nat.beq (kind l) 1 with
    | true =>
      have r := and_rep k m N T t (dd l) (σ l) G hG
      exact repU_congr k m N _ _ _ _ (fun u x => by
          show cond (Nat.beq (kind l) 0) _ (cond (Nat.beq (kind l) 1) _ _) = _; rw [h0, h1])
        (by show RepU k m N (cond (Nat.beq (kind l) 0) _ (cond (Nat.beq (kind l) 1) _ _))
              (cond (Nat.beq (kind l) 0) _ (cond (Nat.beq (kind l) 1) _ _)) _
            rw [h0, h1]; exact r)
    | false =>
      cases h2' : Nat.beq (kind l) 2 with
      | true =>
        obtain ⟨hU, hM, hD⟩ := h2 l h2'
        have r := repU_clamp k m N _ _ (UU l) hU _
          (modpa_rep k hk hp m N T t (ee l) (Sz l) (UU l) (MM l) (DD l) (cc l) (ww l) G (repU_succ k m N T t G hG) hM hD)
        exact repU_congr k m N _ _ _ _ (fun u x => by
            show cond (Nat.beq (kind l) 0) _ (cond (Nat.beq (kind l) 1) _ (cond (Nat.beq (kind l) 2) _ _)) = _
            rw [h0, h1, h2'])
          (by show RepU k m N (cond (Nat.beq (kind l) 0) _ (cond (Nat.beq (kind l) 1) _ (cond (Nat.beq (kind l) 2) _ _)))
                (cond (Nat.beq (kind l) 0) _ (cond (Nat.beq (kind l) 1) _ (cond (Nat.beq (kind l) 2) _ _))) _
              rw [h0, h1, h2']; exact r)
      | false =>
        have r := not_rep k m N T t G hG
        exact repU_congr k m N _ _ _ _ (fun u x => by
            show cond (Nat.beq (kind l) 0) _ (cond (Nat.beq (kind l) 1) _ (cond (Nat.beq (kind l) 2) _ _)) = _
            rw [h0, h1, h2'])
          (by show RepU k m N (cond (Nat.beq (kind l) 0) _ (cond (Nat.beq (kind l) 1) _ (cond (Nat.beq (kind l) 2) _ _)))
                (cond (Nat.beq (kind l) 0) _ (cond (Nat.beq (kind l) 1) _ (cond (Nat.beq (kind l) 2) _ _))) _
              rw [h0, h1, h2']; exact r)

/-- **Grolmusz-Tardos Theorem 3.13, deterministic, layers MOD_p / AND / MOD_{p^e} / NOT over MOD_m-of-AND bottoms.** -/
theorem gt313_iter (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (m : Nat) (hm : 1 ≤ m) (B'' j L r l : Nat)
    (hL : (k + 1) ^ j = L) (hr0 : 0 < r) (hr : md r (m * L) ≠ 0) (kind Sz : Nat → Nat) (cc : Nat → Nat → Nat)
    (ww : Nat → Nat → Nat → Nat) (dd : Nat → Nat) (σ : Nat → Nat → Nat → Nat) (ee UU MM DD : Nat → Nat)
    (h2 : ∀ l, Nat.beq (kind l) 2 = true → 1 ≤ UU l ∧
      (∀ u, u < UU l → ∀ i, i < ee l → lenS (subs (wiresN (Sz l) (cc l u) (ww l u) (Sz l)) (pp (k + 1) i)) ≤ MM l) ∧
      (∀ i, i < ee l → pp (k + 1) i ≤ DD l))
    (N : Nat) (h : Nat → Nat → Bool) (Mo : Nat → List (Nat × Nat × List Nat)) (b : Nat → Nat → Nat) (S Dg : Nat)
    (hM : ∀ u M, M ∈ Mo u → u < S ∧ M.1 ≠ M.2.1)
    (hroom : (Dg + 1) * ((Dg + 1) * ((m + r * B'') * L)) + (N + 2 * sJ (fun u => (Mo u).length) S) ≤ N * (Dg + 1))
    (hB : m ^ iterT (ftK k kind dd ee DD) 1 l * (m - 1) < m + r * B'')
    (hf : ∀ x : Nat → Bool, iterC (opK k kind Sz cc ww dd σ ee UU) (mB m N h Mo b) l 0 x =
      Nat.beq (md r (linF (fun _ => 1) x N)) 0) :
    ¬ ((LibAccGTBlock.cB (m + r * B'') m - 1) ^ L * iterT (fTK k kind Sz dd ee UU MM DD) 1 l <
      LibAccGTBlock.cB (m + r * B'') m ^ L) := by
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
  have hrest := iter_restr (opK k kind Sz cc ww dd σ ee UU) (opK_local k kind Sz cc ww dd σ ee UU) (mB m N h Mo b)
    l r N ((m + r * B'') * L) (nthD (tk ((m + r * B'') * L) I)) hinj hN hf
  exact iter_exp k hk hp m hm B'' j L r hL hr0 hr _ _ _
    (iter_rep k m ((m + r * B'') * L) _ _ _ (opK_pres k hk hp m ((m + r * B'') * L) kind Sz cc ww dd σ ee UU MM DD h2)
      _ 1 1 hrep l) hB hrest

end LibAccGTLayers

#print axioms LibAccGTLayers.iter_rep
#print axioms LibAccGTLayers.iter_comp
#print axioms LibAccGTLayers.iter_exp
#print axioms LibAccGTLayers.iter_restr
#print axioms LibAccGTLayers.cl_lt
#print axioms LibAccGTLayers.repU_clamp
#print axioms LibAccGTLayers.sumG_congrI
#print axioms LibAccGTLayers.repU_succ
#print axioms LibAccGTLayers.opK_local
#print axioms LibAccGTLayers.opK_pres
#print axioms LibAccGTLayers.gt313_iter
