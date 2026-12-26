/-
  T330 piece 3184. found/Pnp3184 -- H67 route (i), MagU piece MU3c-28b-6r7: the candidate output length bound. The
  candidate output at y is the code of the pair (ansOf qf c0 xs y, pt (enc c0 y)) behind an enc with an empty tail
  (Pnp3106.candP2_codeL), so with |ansOf| <= M and the point code at most P its length is at most BP M P + BP M P + 2
  (hl_cand). The PE BhE QM QP evaluates to that bound at pe QM n and pe QP n (pe_BhE). Every candidate y of ys gives a
  pair of usOf2 (mem_usOf2), so the pair bounds hpb of the loop give the candidate output bound with Bh = BhE QM QP
  (hl_state).
    * hl_cand, BhE, pe_BhE, mem_usOf2, hl_state.
  CIC dependence: none.
-/
import found.Pnp3180
namespace Found.Pnp3184
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Pnp3 (PE pe)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp614 (cList)
open Found.Pnp3051 (BP pair_code)
open Found.Pnp3061 (ansOf)
open Found.Pnp3101 (candP2)
open Found.Pnp3102 (usOf2)
open Found.Pnp3106 (candP2_codeL)

variable {T : Ty}

/-- **the length of one candidate output.** -/
theorem hl_cand (qf Pt : List Bool -> List Bool) (pt2 : List Bool -> Ty.D T) (c0 y : List Bool)
    (hPt : Pt (enc c0 y) = cV (vc T (pt2 (enc c0 y)))) (xs : List (List Bool)) (M P : Nat)
    (hA : (ansOf qf c0 xs y).length <= M) (hP : (cV (vc T (pt2 (enc c0 y)))).length <= P) :
    (candP2 qf Pt (enc (enc (cList (fun x => x) xs) c0) (enc y []))).length <= BP M P + BP M P + 2 := by
  rw [candP2_codeL qf Pt pt2 c0 y hPt xs, enc_len]
  have h := pair_code (T := T) M P (ansOf qf c0 xs y) (pt2 (enc c0 y)) hA hP
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h h) 2) 0

/-- the candidate output bound as a polynomial expression. -/
def BhE (QM QP : PE) : PE :=
  .add (.add (.add (.add (.add (.add (.mul QM (.c 18)) (.c 2)) (.add (.mul QM (.c 18)) (.c 2))) (.c 2)) QP)
    (.add (.add (.add (.add (.mul QM (.c 18)) (.c 2)) (.add (.mul QM (.c 18)) (.c 2))) (.c 2)) QP)) (.c 2)

theorem pe_BhE (QM QP : PE) (n : Nat) : pe (BhE QM QP) n = BP (pe QM n) (pe QP n) + BP (pe QM n) (pe QP n) + 2 := rfl

theorem mem_usOf2 (qf : List Bool -> List Bool) (pt2 : List Bool -> Ty.D T) (c0 : List Bool) (xs : List (List Bool)) :
    forall (ys : List (List Bool)) (y : List Bool), y ∈ ys ->
      List.Mem ((ansOf qf c0 xs y, pt2 (enc c0 y)) : List Bool × Ty.D T) (usOf2 qf pt2 c0 xs ys)
  | _ :: _, _, .head _ => .head _
  | _ :: ys, y, .tail _ h => .tail _ (mem_usOf2 qf pt2 c0 xs ys y h)

/-- **the candidate output bound of a loop state from the pair bounds.** -/
theorem hl_state (qf Pt : List Bool -> List Bool) (pt2 : List Bool -> Ty.D T) (c0 : List Bool)
    (xs ys : List (List Bool)) (hPt : forall y, Pt (enc c0 y) = cV (vc T (pt2 (enc c0 y))))
    (QM QP : PE) (n : Nat)
    (hpb : forall p, List.Mem p (usOf2 qf pt2 c0 xs ys) -> p.1.length <= pe QM n /\ (cV (vc T p.2)).length <= pe QP n) :
    forall y, y ∈ ys -> (candP2 qf Pt (enc (enc (cList (fun x => x) xs) c0) (enc y []))).length <= pe (BhE QM QP) n := by
  intro y hy
  have h := hpb _ (mem_usOf2 qf pt2 c0 xs ys y hy)
  rw [pe_BhE]
  exact hl_cand qf Pt pt2 c0 y (hPt y) xs (pe QM n) (pe QP n) h.1 h.2

end Found.Pnp3184

#print axioms Found.Pnp3184.hl_cand
#print axioms Found.Pnp3184.pe_BhE
#print axioms Found.Pnp3184.mem_usOf2
#print axioms Found.Pnp3184.hl_state
