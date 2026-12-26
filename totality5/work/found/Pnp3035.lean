/-
  T330 piece 3035. found/Pnp3035 -- H67 route (i), MagU piece MU2a: the threshold question as a test under NP_RM in P_RM.
  The uniform decider asks HitL on strings computed from its input. HitL is in NP_RM (Pnp2676 np_HitL), so under the
  hypothesis NP_RM in P_RM (kept as a theorem hypothesis, never an axiom) it has a decider, and HitL composed with any
  computable query map is a test of Pnp1010 (hit_bf). On honest query strings the answer is the counter's question
  hitZ (hit_eq, from Pnp2676 hit_HitL), so the answers the uniform round reads are computed by one program.
    * NPinP, hit_bf, bool_eq_iff, hit_eq.
  CIC dependence: none.
-/
import found.Pnp2676
import found.Pnp1111
namespace Found.Pnp3035
set_option autoImplicit false
open Found.Owf219 (CompF)
open Found.Pnp1010 (BF)
open Found.Owf4 (InPrm InNPrm)
open Found.Pnp2676 (HitL np_HitL hIn)

/-- the hypothesis NP_RM in P_RM. -/
def NPinP : Prop := forall L : List Bool -> Bool, InNPrm L -> InPrm L

/-- **under NP_RM in P_RM, the question HitL on computed strings is a test.** -/
theorem hit_bf (hp : NPinP) (h : List Bool -> List Bool) (ch : CompF Found.Pnp267.T h) :
    BF Found.Pnp267.T (fun x => HitL (h x)) :=
  match hp HitL np_HitL with
  | ⟨D, e, hD⟩ => Found.Pnp1062.bf_dec HitL D e hD h ch

theorem bool_eq_iff (a b : Bool) (h : a = true <-> b = true) : a = b := by
  cases a with
  | true => exact (h.mp rfl).symm
  | false =>
    cases b with
    | false => rfl
    | true => exact absurd (h.mpr rfl) (fun e => Bool.noConfusion e)

/-- **on honest strings the answer is the counter's question.** -/
theorem hit_eq (n L l m : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) (s t : List Bool)
    (hs : s.length = m * (l * L + 1)) :
    HitL (hIn l L n m (Found.Pnp4.enc (Found.Pnp23.tr (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])).length)
        (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])))) (false :: Found.Pnp2654.zs (l * L)) s t) =
      Found.Pnp2644.hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q) (s ++ t) :=
  bool_eq_iff _ _ (Found.Pnp2676.hit_HitL n L l m f q s t hs)

end Found.Pnp3035

#print axioms Found.Pnp3035.hit_bf
#print axioms Found.Pnp3035.bool_eq_iff
#print axioms Found.Pnp3035.hit_eq
