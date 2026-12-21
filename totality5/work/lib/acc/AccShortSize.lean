/-
  lib/acc/AccShortSize.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, ACC0[p^e] case with short seeds):
  the size of the SYM gate over AND gates of AccFqShape.sym_short_gl. With (Dn, Nn) = DNfun2 (layT Gl []) (bdOf Eg Gl) 1 1
  the degree and norm bounds of one folded seed polynomial (the same for every seed, dn_layT), every AND gate of topS has
  fan-in at most 3^j · (Dn · k) and topS has at most Q · (#Seeds · aN j (Nn^k)) AND gates, Q = p^(2^j) (short_size).
    FanL, fan_sym              fan-in bound of the AND list of a polynomial of degree ≤ D
    degLe_powP, norm_powP      degree and norm of P^k
    dn_layT                    the fold bounds do not depend on the seeds
    AllP, allP_of_sum          every element of a list with zero bad count passes
    short_size                 fan-in and number of ANDs of topS
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFqShape

namespace LibAccShortSize
open DetChain LibRing LibPoly LibDist LibInt LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccGoodMajor LibAccTopMajC
  LibAccTopMaj LibAccMultilin LibAccEvalI LibAccGateI LibAccBMod LibAccDepthSeed LibAccDepthBd LibAccFold2
  LibAccTopOne LibAccLayerC LibAccMajSum LibAccTopSum LibAccTopSym LibAccPolAnd LibAccSymSeed LibAccFoldStep
  LibAccMajShort LibAccTopMajS LibAccUnionL LibAccFqGate LibAccFqOr LibAccFqVec LibAccGoodSeed LibAccMajFinal
  LibAccSymShort LibAccFqShape LibAccSubstI LibAccDegI LibAccNormI LibAccFoldI LibAccSeedBit LibAccGateDeg

/-- every AND gate reads at most D wires. -/
def FanL (D : Nat) : List (List Nat) → Prop
  | [] => True
  | a :: l => a.length ≤ D ∧ FanL D l

theorem fan_app {D : Nat} (r : List (List Nat)) (hr : FanL D r) : ∀ l, FanL D l → FanL D (appL l r)
  | [], _ => hr
  | _ :: l, ⟨h1, h2⟩ => ⟨h1, fan_app r hr l h2⟩

theorem fan_repL {D : Nat} (ms : List Nat) (h : ms.length ≤ D) : ∀ c, FanL D (repL ms c)
  | 0 => trivial
  | c + 1 => ⟨h, fan_repL ms h c⟩

theorem fan_posL {D : Nat} : ∀ P : List (Int × List Nat), degLe D P → FanL D (posL P)
  | [], _ => trivial
  | (c, ms) :: r, ⟨h1, h2⟩ => fan_app _ (fan_posL r h2) _ (fan_repL ms h1 c.toNat)

theorem fan_negL {D : Nat} : ∀ P : List (Int × List Nat), degLe D P → FanL D (negL P)
  | [], _ => trivial
  | (c, ms) :: r, ⟨h1, h2⟩ => fan_app _ (fan_negL r h2) _ (fan_repL ms h1 (-c).toNat)

theorem fan_repK {D : Nat} (l : List (List Nat)) (h : FanL D l) : ∀ K, FanL D (repK l K)
  | 0 => trivial
  | K + 1 => fan_app _ (fan_repK l h K) l h

theorem fan_sym {D : Nat} (P : List (Int × List Nat)) (h : degLe D P) (K : Nat) : FanL D (symL P K) :=
  fan_app _ (fan_repK _ (fan_negL P h) K) _ (fan_posL P h)

theorem degLe_powP {D : Nat} (P : List (Int × List Nat)) (h : degLe D P) : ∀ k, degLe (D * k) (powP P k)
  | 0 => ⟨Nat.le_refl 0, trivial⟩
  | k + 1 => degLe_mulI (powP P k) P (degLe_powP P h k) h

theorem norm_powP (P : List (Int × List Nat)) : ∀ k, norm (powP P k) = norm P ^ k
  | 0 => rfl
  | k + 1 => by show norm (mulI (powP P k) P) = norm P ^ k * norm P; rw [norm_mulI, norm_powP P k]

theorem dn_layT : ∀ (Gl : GL) (σ σ' : List (List (List Nat))) (Bd : List (Nat × Nat)) (D N : Nat),
    DNfun2 (layT Gl σ) Bd D N = DNfun2 (layT Gl σ') Bd D N
  | [], _, _, _, _, _ => rfl
  | (_, _, _, _) :: Gl, σ, σ', Bd, _, _ => dn_layT Gl (tlS σ) (tlS σ') (tlB Bd) _ _

/-- every element passes Q. -/
def AllP {A : Type} (Q : A → Prop) : List A → Prop
  | [] => True
  | a :: l => Q a ∧ AllP Q l

theorem allP_of_sum {A : Type} (c : A → Bool) (Q : A → Prop) (hQ : ∀ a, c a = true → Q a) :
    ∀ l : List A, sumS (fun a => bv (!c a)) l = 0 → AllP Q l
  | [], _ => trivial
  | a :: l, h => by
    have h' : bv (!c a) + sumS (fun a => bv (!c a)) l = 0 := h
    exact ⟨hQ a (bv_eq_zero (Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h')))),
      allP_of_sum c Q hQ l (Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h')))⟩

theorem allP_ampL {α : Type} (j k D N : Nat) (P : α → PolI) :
    ∀ ss : List α, AllP (fun σ => degLe D (P σ) ∧ norm (P σ) ≤ N) ss →
      DegAll (3 ^ j * (D * k)) (ampL j (polsL k P ss)) ∧ NormLe (aN j (N ^ k)) (ampL j (polsL k P ss)) ∧
      lenP (ampL j (polsL k P ss)) = lenS ss
  | [], _ => ⟨trivial, trivial, rfl⟩
  | σ :: ss, ⟨⟨hd, hn⟩, h⟩ => by
    have ih := allP_ampL j k D N P ss h
    refine ⟨⟨degLe_ampI j _ (degLe_powP _ hd k), ih.1⟩, ⟨?_, ih.2.1⟩, ?_⟩
    · rw [norm_ampI, norm_powP]; exact aN_mono j (LibAccFqLayer.pow_le hn k)
    · show lenP (ampL j (polsL k P ss)) + 1 = lenS ss + 1; rw [ih.2.2]

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat)

/-- **Fan-in and number of AND gates of the short-seed SYM gate.** -/
theorem short_size (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero) (hK : NoZD K) (h10 : K.one ≠ K.zero)
    (e : Nat) (hF : ∀ a : R, pw K a ((k + 1) ^ (e + 1)) = a) (Gl : GL) (Eg : Nat) (hG : GLStat Eg Gl)
    (hAK : AllK k Gl) (els : List R) (t : Nat) (hT : AllT t Gl) (w j : Nat) :
    FanL (3 ^ j * ((DNfun2 (layT Gl []) (bdOf Eg Gl) 1 1).1 * k)) (topS K k (e + 1) Gl (bdOf Eg Gl) w j els t) ∧
    lenL (topS K k (e + 1) Gl (bdOf Eg Gl) w j els t) ≤
      sqNat (k + 1) j * (lenS (tupL (tupL (prodL els els) t) Gl.length) * aN j ((DNfun2 (layT Gl []) (bdOf Eg Gl) 1 1).2 ^ k)) := by
  have hall := allP_of_sum (allc (allc (fun _ => true) t) Gl.length)
    (fun σs => degLe (DNfun2 (layT Gl []) (bdOf Eg Gl) 1 1).1 (foldB2 (layT Gl (toVec K k (e + 1) Gl σs)) (bdOf Eg Gl) 1 1 (varI w)).1 ∧
      norm (foldB2 (layT Gl (toVec K k (e + 1) Gl σs)) (bdOf Eg Gl) 1 1 (varI w)).1 ≤ (DNfun2 (layT Gl []) (bdOf Eg Gl) 1 1).2)
    (fun σs hs => by
      have hb := foldB2_bound (layT Gl (toVec K k (e + 1) Gl σs)) (bdOf Eg Gl) 1 1 (varI w)
        (bd_shape K k hp hc hK h10 (e + 1) hF [] t Eg Gl σs hG hAK hT hs) (degLe_varI w) (norm_varI1 w)
      rw [dn_layT Gl (toVec K k (e + 1) Gl σs) [] (bdOf Eg Gl) 1 1] at hb
      exact hb)
    (tupL (tupL (prodL els els) t) Gl.length)
    (tup_allc (allc (fun _ => true) t) (tupL (prodL els els) t)
      (tup_allc (fun _ => true) (prodL els els) (allc_true _) t) Gl.length)
  have ha := allP_ampL j k _ _ (fun σs => (foldB2 (layT Gl (toVec K k (e + 1) Gl σs)) (bdOf Eg Gl) 1 1 (varI w)).1) _ hall
  refine ⟨fan_sym _ (degLe_sumP _ _ ha.1) _, ?_⟩
  refine Nat.le_trans (len_top (Nat.zero_lt_succ k) j _) (Nat.mul_le_mul_left _ ?_)
  have hn := norm_sumP_le _ _ ha.2.1
  rw [ha.2.2] at hn
  exact hn

end LibAccShortSize

#print axioms LibAccShortSize.fan_app
#print axioms LibAccShortSize.fan_repL
#print axioms LibAccShortSize.fan_posL
#print axioms LibAccShortSize.fan_negL
#print axioms LibAccShortSize.fan_repK
#print axioms LibAccShortSize.fan_sym
#print axioms LibAccShortSize.degLe_powP
#print axioms LibAccShortSize.norm_powP
#print axioms LibAccShortSize.dn_layT
#print axioms LibAccShortSize.allP_of_sum
#print axioms LibAccShortSize.allP_ampL
#print axioms LibAccShortSize.short_size
