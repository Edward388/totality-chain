/-
  lib/acc/AccSeedPar2.lean — T46 shared library, P vs NP cell 5' (round 34, step (c') of the conversion Conv): the
  side-by-side seeds of AccSeedPar without any bound on wire numbers. Gate (or variable) v of seed σ gets the number
  enc σ v = 2^σ · (2v + 1), which is decoded exactly (dec, by halving), so the renamed gate polynomials read the right
  seed's point whatever variables they use.
    enc, dec, dec_enc    dec (enc σ v) = (σ, v)
    parQ                 the side-by-side point i ↦ p (dec i).1 (dec i).2
    parL2, reads_par2    side-by-side layers; per-seed Reads ⇒ Reads, no width hypothesis
    topR2, evalI_topR2   the top sum Σ_{σ < S} varI (enc σ out) reads Σ_σ w σ out;  norm_topR2: its norm is S
    par_value2           all seeds side by side folded once (AccFoldAuto.foldAu_value)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSeedLay

namespace LibAccSeedPar2
open LibAccEvalI LibAccBMod LibAccFoldGen LibMod LibAccSubstI LibAccSeedPar LibAccSeedTop LibAccFoldAuto LibAccGateI
  LibAccNormI LibAccFoldStep LibAccDepthSeed

def enc (σ v : Nat) : Nat := 2 ^ σ * (2 * v + 1)

/-- decoding with fuel f. -/
def decF : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | f + 1, i => cond (Nat.beq (md 2 i) 0) ((decF f (dv 2 i)).1 + 1, (decF f (dv 2 i)).2) (0, dv 2 i)

def dec (i : Nat) : Nat × Nat := decF (i + 1) i

theorem md2_odd (v : Nat) : md 2 (2 * v + 1) = 1 ∧ dv 2 (2 * v + 1) = v :=
  md_unique (n := 2) (by decide) (show 2 * v + 1 = 2 * v + 1 from rfl)

theorem md2_even (x : Nat) : md 2 (2 * x) = 0 ∧ dv 2 (2 * x) = x :=
  md_unique (n := 2) (by decide) (show 2 * x = 2 * x + 0 from rfl)

theorem decF_enc : ∀ (σ v f : Nat), σ < f → decF f (enc σ v) = (σ, v)
  | 0, v, f + 1, _ => by
    show cond (Nat.beq (md 2 (1 * (2 * v + 1))) 0) ((decF f (dv 2 (1 * (2 * v + 1)))).1 + 1, (decF f (dv 2 (1 * (2 * v + 1)))).2)
      (0, dv 2 (1 * (2 * v + 1))) = (0, v)
    rw [Nat.one_mul, (md2_odd v).1, (md2_odd v).2]; rfl
  | σ + 1, v, f + 1, h => by
    have e : enc (σ + 1) v = 2 * enc σ v := by
      show 2 ^ σ * 2 * (2 * v + 1) = 2 * (2 ^ σ * (2 * v + 1))
      generalize 2 ^ σ = a
      lib_nat
    show decF (f + 1) (enc (σ + 1) v) = (σ + 1, v)
    rw [e]
    show cond (Nat.beq (md 2 (2 * enc σ v)) 0) ((decF f (dv 2 (2 * enc σ v))).1 + 1, (decF f (dv 2 (2 * enc σ v))).2)
      (0, dv 2 (2 * enc σ v)) = (σ + 1, v)
    rw [(md2_even _).1, (md2_even _).2, decF_enc σ v f (Nat.lt_of_succ_lt_succ h)]; rfl

theorem lt_two_pow : ∀ σ : Nat, σ < 2 ^ σ
  | 0 => Nat.zero_lt_one
  | σ + 1 => by
    rw [Nat.pow_succ]
    have := lt_two_pow σ
    exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ this) (show 2 ^ σ + 1 ≤ 2 ^ σ * 2 by
      rw [Nat.mul_two]; exact Nat.add_le_add_left (Nat.lt_of_le_of_lt (Nat.zero_le σ) this) _)

theorem dec_enc (σ v : Nat) : dec (enc σ v) = (σ, v) :=
  decF_enc σ v _ (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (lt_two_pow σ))
    (show 2 ^ σ ≤ enc σ v from Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))))

def parQ (p : Nat → Nat → Int) (i : Nat) : Int := p (dec i).1 (dec i).2

theorem parQ_enc (p : Nat → Nat → Int) (σ v : Nat) : parQ p (enc σ v) = p σ v := by
  unfold parQ; rw [dec_enc]

def parL2 : List (Nat × Nat) → (Nat → List LayG) → List LayG
  | [], _ => []
  | (m, j) :: sh, f =>
    (m, j, (fun i => renI (enc (dec i).1) ((hdG (f (dec i).1)).2.2.1 (dec i).2)),
      parQ (fun σ => (hdG (f σ)).2.2.2)) :: parL2 sh (fun σ => tlG (f σ))

def Shape2 : List (Nat × Nat) → List LayG → Prop
  | [], Ls => Ls = []
  | (m, j) :: sh, Ls => ∃ Q p T, Ls = (m, j, Q, p) :: T ∧ Shape2 sh T

/-- **Side-by-side layers read side-by-side values (no width bound).** -/
theorem reads_par2 : ∀ (sh : List (Nat × Nat)) (f : Nat → List LayG) (w : Nat → Nat → Int),
    (∀ σ, Shape2 sh (f σ)) → (∀ σ, Reads (w σ) (f σ)) → Reads (parQ w) (parL2 sh f)
  | [], _, _, _, _ => trivial
  | (m, j) :: sh, f, w, hS, hR => by
    show 0 < m ∧ (∀ i, bmod m (evalI (renI (enc (dec i).1) ((hdG (f (dec i).1)).2.2.1 (dec i).2))
        (parQ (fun σ => (hdG (f σ)).2.2.2))) = parQ w i ∧ (parQ w i = 0 ∨ parQ w i = 1)) ∧
      Reads (parQ (fun σ => (hdG (f σ)).2.2.2)) (parL2 sh (fun σ => tlG (f σ)))
    have key : ∀ σ, ∃ Q p T, f σ = (m, j, Q, p) :: T ∧ Shape2 sh T := hS
    refine ⟨?_, ?_, ?_⟩
    · match key 0 with
      | ⟨Q, p, T, e, _⟩ =>
        have h0 := hR 0
        rw [e] at h0
        exact h0.1
    · intro i
      match key (dec i).1 with
      | ⟨Q, p, T, e, _⟩ =>
        have hr := hR (dec i).1
        rw [e] at hr
        have e2 : evalI (renI (enc (dec i).1) ((hdG (f (dec i).1)).2.2.1 (dec i).2))
            (parQ (fun σ => (hdG (f σ)).2.2.2)) = evalI (Q (dec i).2) p := by
          rw [e, evalI_renI]
          exact evalI_congr (fun v => by
            show parQ (fun σ => (hdG (f σ)).2.2.2) (enc (dec i).1 v) = p v
            rw [parQ_enc, e]; rfl) _
        rw [e2]
        exact hr.2.1 (dec i).2
    · have hS' : ∀ σ, Shape2 sh (tlG (f σ)) := fun σ => match key σ with
        | ⟨Q, p, T, e, hT⟩ => by rw [e]; exact hT
      have hR' : ∀ σ, Reads (hdG (f σ)).2.2.2 (tlG (f σ)) := fun σ => match key σ with
        | ⟨Q, p, T, e, _⟩ => by
          have hr := hR σ
          rw [e] at hr; rw [e]; exact hr.2.2
      exact reads_par2 sh (fun σ => tlG (f σ)) (fun σ => (hdG (f σ)).2.2.2) hS' hR'

def topR2 (out : Nat) : Nat → PolI
  | 0 => []
  | S + 1 => varI (enc S out) ++ topR2 out S

theorem evalI_topR2 (out : Nat) (w : Nat → Nat → Int) : ∀ S, evalI (topR2 out S) (parQ w) = sumO w out S
  | 0 => rfl
  | S + 1 => by
    show evalI (varI (enc S out) ++ topR2 out S) (parQ w) = w S out + sumO w out S
    rw [evalI_app, evalI_varI, parQ_enc, evalI_topR2 out w S]

theorem norm_topR2 (out : Nat) : ∀ S, norm (topR2 out S) = S
  | 0 => rfl
  | S + 1 => by
    show norm (varI (enc S out) ++ topR2 out S) = S + 1
    rw [norm_app, norm_topR2 out S]
    show (1 : Int).natAbs + 0 + S = S + 1
    rw [Nat.add_comm]; rfl

theorem allM2_parL2 : ∀ (sh : List (Nat × Nat)) (f : Nat → List LayG), ShM2 sh → AllM2 (parL2 sh f)
  | [], _, _ => trivial
  | (_, _) :: sh, _, ⟨hm, hs⟩ => ⟨hm, allM2_parL2 sh _ hs⟩

/-- **All seeds side by side, folded once: the sum of the seed outputs is a nested residue of one polynomial.** -/
theorem par_value2 (sh : List (Nat × Nat)) (hsh : ShM2 sh) (f : Nat → List LayG) (w : Nat → Nat → Int)
    (hS : ∀ σ, Shape2 sh (f σ)) (hR : ∀ σ, Reads (w σ) (f σ)) (out S : Nat) :
    sumO w out S = nest (foldAu (parL2 sh f) (topR2 out S)).2
      (evalI (foldAu (parL2 sh f) (topR2 out S)).1 (botG (parQ w) (parL2 sh f))) := by
  rw [← evalI_topR2 out w S]
  exact foldAu_value _ _ _ (readsM_of _ _ (reads_par2 sh f w hS hR) (allM2_parL2 sh f hsh))

end LibAccSeedPar2

#print axioms LibAccSeedPar2.md2_odd
#print axioms LibAccSeedPar2.md2_even
#print axioms LibAccSeedPar2.decF_enc
#print axioms LibAccSeedPar2.lt_two_pow
#print axioms LibAccSeedPar2.dec_enc
#print axioms LibAccSeedPar2.parQ_enc
#print axioms LibAccSeedPar2.reads_par2
#print axioms LibAccSeedPar2.evalI_topR2
#print axioms LibAccSeedPar2.norm_topR2
#print axioms LibAccSeedPar2.allM2_parL2
#print axioms LibAccSeedPar2.par_value2
