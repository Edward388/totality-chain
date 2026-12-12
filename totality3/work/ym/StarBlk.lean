/-
  ym/StarBlk — T45C-g7c step 7b: conjugating any one link block b (U_b ↦ U_b*), or any list of blocks, does not
  change the product Haar integral over b + 1 + p links, for every Haar integral h of a gauge group G.  The block b
  is brought to the front by the reversal of the first b + 1 blocks (RevPart), conjugated there (StarB0), and sent
  back.  With the reversal of the first 2k blocks this gives the invariance of the integral under the lattice
  reflection θ of time-like links (lower link ↦ upper link, conjugated).
    starB          conjugation of the block b
    integN_starB   integN (b + 1 + p) (starB b F) = integN (b + 1 + p) F
    starL          conjugation of a list of blocks (each below the number of links)
    integN_starL   integN n (starL bs F) = integN n F
    thetaP         the reflection: reversal of the first 2k blocks, then conjugation of the listed blocks
    integN_theta   integN (2k + p) (thetaP F) = integN (2k + p) F
  Lean 4 core only, no axioms.
-/
import ym.StarB0
import ym.RevPart

namespace StarBlk

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP RevBlock RevPart StarB0

/-- conjugation of the block b (through the reversal of the first b + 1 blocks) -/
def starB (N b : Nat) (F : MP) : MP := revP (2 * N * N) (b + 1) (subst (star0 N) (revP (2 * N * N) (b + 1) F))

/-- conjugation of a list of blocks -/
def starL (N : Nat) : List Nat → MP → MP
  | [], F => F
  | b :: bs, F => starB N b (starL N bs F)

/-- the reflection of the first 2k blocks with the listed blocks conjugated -/
def thetaP (N k : Nat) (bs : List Nat) (F : MP) : MP := starL N bs (revP (2 * N * N) (k + k) F)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **conjugating one block does not change the product Haar integral** -/
theorem integN_starB (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (b p : Nat) (F : MP) :
    integN G h (b + 1 + p) (starB G.N b F) = integN G h (b + 1 + p) F := by
  unfold starB
  rw [integN_revP G h (b + 1) p, show b + 1 + p = b + p + 1 by lib_nat,
    integN_star0 G h hh hgrp hOX (b + p), show b + p + 1 = b + 1 + p by lib_nat, integN_revP G h (b + 1) p]

theorem lt_split {b n : Nat} (hb : b < n) : ∃ p, n = b + 1 + p := by
  obtain ⟨p, e⟩ := LibNatSub.le_ex (show b + 1 ≤ n from hb)
  exact ⟨p, e⟩

include hh in
/-- **conjugating any list of blocks below n does not change the n-link integral** -/
theorem integN_starL (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (n : Nat) :
    ∀ (bs : List Nat), (∀ b, b ∈ bs → b < n) → ∀ F : MP, integN G h n (starL G.N bs F) = integN G h n F
  | [], _, _ => rfl
  | b :: bs, hbs, F => by
    show integN G h n (starB G.N b (starL G.N bs F)) = _
    obtain ⟨p, e⟩ := lt_split (hbs b (List.Mem.head _))
    have ih := integN_starL hgrp hOX n bs (fun c hc => hbs c (List.Mem.tail _ hc)) F
    rw [e] at ih ⊢
    rw [integN_starB G h hh hgrp hOX b p, ih]

include hh in
/-- **the reflection θ of the first 2k links (with conjugated blocks) preserves the integral** -/
theorem integN_theta (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (k p : Nat) (bs : List Nat)
    (hbs : ∀ b, b ∈ bs → b < k + k + p) (F : MP) :
    integN G h (k + k + p) (thetaP G.N k bs F) = integN G h (k + k + p) F := by
  unfold thetaP
  rw [integN_starL G h hh hgrp hOX (k + k + p) bs hbs, integN_revP G h (k + k) p]

end

end StarBlk

#print axioms StarBlk.integN_starB
#print axioms StarBlk.lt_split
#print axioms StarBlk.integN_starL
#print axioms StarBlk.integN_theta
