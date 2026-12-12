/-
  lang/PLine11 — T51 / G4 (b2), (E1b uniform) tool (U1b): **a nonzero 2 × 2 matrix X = [[a, b], [c, d]] over 𝔽_p with
  det X = 0 is killed by exactly one line of 𝔽_p²**: with the p + 1 lines [1 : t] (t ∈ 𝔽_p) and [0 : 1],
    Σ_t [a + b t = 0 ∧ c + d t = 0] + [b = 0 ∧ d = 0] = 1.
  (The left ideals of norm p of M₂(𝔽_p) are {X : X ℓ = 0}; so x ∈ Λ \ pΛ with p | N x lies in exactly one of them.)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.LinCount
import lang.G4Gen
import lang.HeckePrime
import lib.RingTac

namespace PLine11

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

/-- the number of lines killed by X. -/
def lines (a b c d : Zp (2 * m + 1 + 1)) : Int :=
  sumK LibInt.intR (fun t => delta LibInt.intR ((𝔽).add a ((𝔽).mul b t), (𝔽).add c ((𝔽).mul d t)) ((𝔽).zero, (𝔽).zero)) (L m)
    + delta LibInt.intR (b, d) ((𝔽).zero, (𝔽).zero)

/-- one coordinate decides when its slope is nonzero: b ≠ 0, det = 0 ⇒ (a + bt = 0 ⇒ c + dt = 0). -/
theorem second_of_first (hpr : ∀ e, Dv e (2 * m + 1 + 1 + 1) → e = 1 ∨ e = 2 * m + 1 + 1 + 1)
    (a b c d t : Zp (2 * m + 1 + 1)) (hb : b ≠ (𝔽).zero)
    (hdet : (𝔽).add ((𝔽).mul a d) ((𝔽).neg ((𝔽).mul b c)) = (𝔽).zero)
    (h1 : (𝔽).add a ((𝔽).mul b t) = (𝔽).zero) : (𝔽).add c ((𝔽).mul d t) = (𝔽).zero := by
  have e : (𝔽).mul b ((𝔽).add c ((𝔽).mul d t)) = (𝔽).zero := by
    calc (𝔽).mul b ((𝔽).add c ((𝔽).mul d t))
        = (𝔽).add ((𝔽).mul d ((𝔽).add a ((𝔽).mul b t))) ((𝔽).neg ((𝔽).add ((𝔽).mul a d) ((𝔽).neg ((𝔽).mul b c)))) := by
          lib_ring
      _ = (𝔽).zero := by rw [h1, hdet]; lib_ring
  rcases G4Gen.mul_eq_zero m hpr _ _ e with e1 | e1
  · exact absurd e1 hb
  · exact e1

/-- with b ≠ 0 the pair condition is the single linear condition b t + a = 0. -/
theorem term_b (hpr : ∀ e, Dv e (2 * m + 1 + 1 + 1) → e = 1 ∨ e = 2 * m + 1 + 1 + 1)
    (a b c d : Zp (2 * m + 1 + 1)) (hb : b ≠ (𝔽).zero)
    (hdet : (𝔽).add ((𝔽).mul a d) ((𝔽).neg ((𝔽).mul b c)) = (𝔽).zero) (t : Zp (2 * m + 1 + 1)) :
    delta LibInt.intR ((𝔽).add a ((𝔽).mul b t), (𝔽).add c ((𝔽).mul d t)) ((𝔽).zero, (𝔽).zero)
      = delta LibInt.intR ((𝔽).add ((𝔽).mul b t) a) (𝔽).zero := by
  have sw : (𝔽).add ((𝔽).mul b t) a = (𝔽).add a ((𝔽).mul b t) := by lib_ring
  unfold delta
  rw [sw]
  by_cases h1 : (𝔽).add a ((𝔽).mul b t) = (𝔽).zero
  · have h2 := second_of_first m hpr a b c d t hb hdet h1
    have hp : ((𝔽).add a ((𝔽).mul b t), (𝔽).add c ((𝔽).mul d t)) = ((𝔽).zero, (𝔽).zero) := by rw [h1, h2]
    rw [ite_pos' _ _ hp, ite_pos' _ _ h1]
  · rw [ite_neg' _ _ (fun e => h1 (congrArg Prod.fst e)), ite_neg' _ _ h1]

/-- the same with the roles of the two rows exchanged (d ≠ 0). -/
theorem term_d (hpr : ∀ e, Dv e (2 * m + 1 + 1 + 1) → e = 1 ∨ e = 2 * m + 1 + 1 + 1)
    (a b c d : Zp (2 * m + 1 + 1)) (hd : d ≠ (𝔽).zero)
    (hdet : (𝔽).add ((𝔽).mul a d) ((𝔽).neg ((𝔽).mul b c)) = (𝔽).zero) (t : Zp (2 * m + 1 + 1)) :
    delta LibInt.intR ((𝔽).add a ((𝔽).mul b t), (𝔽).add c ((𝔽).mul d t)) ((𝔽).zero, (𝔽).zero)
      = delta LibInt.intR ((𝔽).add ((𝔽).mul d t) c) (𝔽).zero := by
  have hdet' : (𝔽).add ((𝔽).mul c b) ((𝔽).neg ((𝔽).mul d a)) = (𝔽).zero := by
    rw [show (𝔽).add ((𝔽).mul c b) ((𝔽).neg ((𝔽).mul d a))
        = (𝔽).neg ((𝔽).add ((𝔽).mul a d) ((𝔽).neg ((𝔽).mul b c))) by lib_ring, hdet]
    lib_ring
  have sw : (𝔽).add ((𝔽).mul d t) c = (𝔽).add c ((𝔽).mul d t) := by lib_ring
  unfold delta
  rw [sw]
  by_cases h1 : (𝔽).add c ((𝔽).mul d t) = (𝔽).zero
  · have h2 := second_of_first m hpr c d a b t hd hdet' h1
    have hp : ((𝔽).add a ((𝔽).mul b t), (𝔽).add c ((𝔽).mul d t)) = ((𝔽).zero, (𝔽).zero) := by rw [h1, h2]
    rw [ite_pos' _ _ hp, ite_pos' _ _ h1]
  · rw [ite_neg' _ _ (fun e => h1 (congrArg Prod.snd e)), ite_neg' _ _ h1]

/-- **a nonzero singular matrix kills exactly one line.** -/
theorem one_line (hpr : ∀ e, Dv e (2 * m + 1 + 1 + 1) → e = 1 ∨ e = 2 * m + 1 + 1 + 1)
    (a b c d : Zp (2 * m + 1 + 1))
    (hdet : (𝔽).add ((𝔽).mul a d) ((𝔽).neg ((𝔽).mul b c)) = (𝔽).zero)
    (hX : ¬ (a = (𝔽).zero ∧ b = (𝔽).zero ∧ c = (𝔽).zero ∧ d = (𝔽).zero)) :
    lines m a b c d = 1 := by
  unfold lines
  by_cases hb : b = (𝔽).zero
  · by_cases hd : d = (𝔽).zero
    · -- the line [0 : 1]; no t works since (a, c) ≠ 0
      have hz : ∀ t, delta LibInt.intR ((𝔽).add a ((𝔽).mul b t), (𝔽).add c ((𝔽).mul d t)) ((𝔽).zero, (𝔽).zero)
          = LibInt.intR.zero := fun t => by
        unfold delta
        apply ite_neg'
        intro e
        have ea : (𝔽).add a ((𝔽).mul b t) = (𝔽).zero := congrArg Prod.fst e
        have ec : (𝔽).add c ((𝔽).mul d t) = (𝔽).zero := congrArg Prod.snd e
        rw [hb] at ea
        rw [hd] at ec
        have ea' : a = (𝔽).zero := by rw [← ea]; lib_ring
        have ec' : c = (𝔽).zero := by rw [← ec]; lib_ring
        exact hX ⟨ea', hb, ec', hd⟩
      rw [sumK_ext LibInt.intR _ _ hz, HeckePrime.zsumR LibInt.intR]
      have hp : (b, d) = ((𝔽).zero, (𝔽).zero) := by rw [hb, hd]
      show LibInt.intR.zero + (if (b, d) = ((𝔽).zero, (𝔽).zero) then LibInt.intR.one else LibInt.intR.zero) = 1
      rw [ite_pos' _ _ hp]
      rfl
    · rw [sumK_ext LibInt.intR _ _ (term_d m hpr a b c d hd hdet),
        LinCount.inner m hpr d c (𝔽).zero hd]
      show 1 + (if (b, d) = ((𝔽).zero, (𝔽).zero) then LibInt.intR.one else LibInt.intR.zero) = 1
      rw [ite_neg' _ _ (fun e => hd (congrArg Prod.snd e))]
      rfl
  · rw [sumK_ext LibInt.intR _ _ (term_b m hpr a b c d hb hdet),
      LinCount.inner m hpr b a (𝔽).zero hb]
    show 1 + (if (b, d) = ((𝔽).zero, (𝔽).zero) then LibInt.intR.one else LibInt.intR.zero) = 1
    rw [ite_neg' _ _ (fun e => hb (congrArg Prod.fst e))]
    rfl

/-- **the zero matrix kills all p + 1 lines.** -/
theorem zero_lines (_hpr : ∀ e, Dv e (2 * m + 1 + 1 + 1) → e = 1 ∨ e = 2 * m + 1 + 1 + 1) :
    lines m (𝔽).zero (𝔽).zero (𝔽).zero (𝔽).zero = ((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 := by
  unfold lines
  have h1 : ∀ t : Zp (2 * m + 1 + 1), delta LibInt.intR ((𝔽).add (𝔽).zero ((𝔽).mul (𝔽).zero t), (𝔽).add (𝔽).zero ((𝔽).mul (𝔽).zero t))
      ((𝔽).zero, (𝔽).zero) = 1 := fun t => by
    unfold delta
    apply ite_pos'
    have e : (𝔽).add (𝔽).zero ((𝔽).mul (𝔽).zero t) = (𝔽).zero := by lib_ring
    rw [e]
  rw [sumK_ext LibInt.intR _ _ h1]
  rw [show sumK LibInt.intR (fun _ => (1 : Int)) (L m) = ((2 * m + 1 + 1 + 1 : Nat) : Int) from LinCount.ones1 m _]
  show _ + (if ((𝔽).zero, (𝔽).zero) = ((𝔽).zero, (𝔽).zero) then LibInt.intR.one else LibInt.intR.zero) = _
  rw [ite_pos' _ _ rfl]
  rfl

end PLine11

#print axioms PLine11.lines
#print axioms PLine11.second_of_first
#print axioms PLine11.term_b
#print axioms PLine11.term_d
#print axioms PLine11.one_line
#print axioms PLine11.zero_lines
