/-
  lib/acc/AccMagWillReq.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, attack (b)): what the Williams
  technique needs from a fixed language L to give it a lower bound. The technique (ACC0-SAT savings + nondeterministic
  hierarchy) refutes "V ∈ ACC0" for its diagonal target V; to get a lower bound for L it needs exactly that L ∈ ACC0
  implies V ∈ ACC0, i.e. a reduction from V to L whose output bits are small ACC0 formulas (non-uniform is enough,
  since the conclusion is a non-uniform class inclusion).
    up_of_red     V x = L (bits r j of x) and an ACC0 formula f for L  ⇒  substA r f is an ACC0 formula for V with
                  size ≤ szA f + lvA f·Sr, depth ≤ dpA f + Dr, moduli ≤ M
    NURed         the requirement: a reduction from V to L by formulas of size ≤ Sr, depth ≤ Dr, moduli ≤ M
                  (no uniformity condition on j ↦ r j)
    will_req      NURed V L and a lower bound for V at size s + lv·Sr, depth d + Dr  ⇒  no formula of size ≤ s,
                  leaves ≤ lv, depth ≤ d computes L
  Murray–Williams (ToC 2017, Thm 1.3, Def 1.1) exclude only reductions whose output bit i is computed from i in
  time n^δ (δ < 1/2) with random access to the input; NURed has no such condition (the gap recorded in PNP_MAG).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagRed

namespace LibAccMagWillReq
open Found.Pnp815 LibAccModelTr LibAccCompose

/-- **Upper bounds pull back along small ACC0 reductions.** -/
theorem up_of_red (V L : (Nat → Bool) → Bool) (r : Nat → AF) (Sr Dr M : Nat)
    (hS : ∀ j, szA (r j) ≤ Sr) (hD : ∀ j, dpA (r j) ≤ Dr) (hM : ∀ j, ModLe M (r j))
    (hred : ∀ x, V x = L (fun j => evA x (r j))) (f : AF) (hf : ∀ y, evA y f = L y) (hm : ModLe M f) :
    szA (substA r f) ≤ szA f + lvA f * Sr ∧ dpA (substA r f) ≤ dpA f + Dr ∧ ModLe M (substA r f) ∧
      ∀ x, evA x (substA r f) = V x :=
  ⟨sz_sub r Sr hS f, dp_sub r Dr hD f, mod_sub r M hM f hm,
   fun x => (ev_sub r x f).trans ((hf _).trans (hred x).symm)⟩

/-- the requirement: a non-uniform reduction from V to L by small ACC0 formulas. -/
def NURed (V L : (Nat → Bool) → Bool) (Sr Dr M : Nat) : Prop :=
  ∃ r : Nat → AF, (∀ j, szA (r j) ≤ Sr) ∧ (∀ j, dpA (r j) ≤ Dr) ∧ (∀ j, ModLe M (r j)) ∧
    ∀ x, V x = L (fun j => evA x (r j))

/-- **The Williams lower bound reaches L exactly through NURed.** -/
theorem will_req (V L : (Nat → Bool) → Bool) (Sr Dr M s lv d : Nat) (hR : NURed V L Sr Dr M)
    (hV : ∀ f : AF, szA f ≤ s + lv * Sr → dpA f ≤ d + Dr → ModLe M f → ∃ x, evA x f ≠ V x) :
    ∀ f : AF, szA f ≤ s → lvA f ≤ lv → dpA f ≤ d → ModLe M f → ∃ y, evA y f ≠ L y :=
  fun f hs hl hd hm => match hR with
  | ⟨r, hS, hD, hM, hred⟩ =>
    match LibAccMagRed.red_lb V L r Sr Dr M s lv d hS hD hM hred hV f hs hl hd hm with
    | ⟨_, hx⟩ => ⟨_, hx⟩

end LibAccMagWillReq

#print axioms LibAccMagWillReq.up_of_red
#print axioms LibAccMagWillReq.will_req
