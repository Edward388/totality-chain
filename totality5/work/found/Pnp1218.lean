/-
  T330 piece 1218. found/Pnp1218 -- the Sigma_2 language of a verifier (route (a)-2, PNP_MAP note 91
  progress 22, step (v): SimOf V xs reads "some y up to tot xs such that for all z1 and z2 up to their
  bounds V holds on [xs, y, z1, z2]"; it is the flip of LD (not V) 1 0 1 0 (Pnp1210), so for V in
  DLINL the flip of SimOf V is a linear Pi_2 language over DLINL (sim_pi2), and SimOf V is true exactly
  when the bounded statement holds (sim_iff); all steps are Boolean, no case split on propositions).

  SimOf; upTo_false, not_not', sim_iff, sim_pi2.
    * SimOf; upTo_false, not_not', sim_iff, sim_pi2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1210
import found.Pnp1110

namespace Found.Pnp1218

open Found.Pnp76 (upTo)
open Found.Pnp768 (srch_iff)
open Found.Pnp1109 (tot Pi2L)
open Found.Pnp1110 (DLINL dlinL_compl)
open Found.Pnp1210 (LD QZ ld_iff qz_iff)

/-- Some y, and for all z1 and z2, V. -/
def SimOf (V : List (List Bool) -> Bool) (xs : List (List Bool)) : Bool := !(LD (fun us => !(V us)) 1 0 1 0 xs)

theorem upTo_false (g : List Bool -> Bool) (B : Nat) (h : upTo g B = false) (w : List Bool) (hw : w.length <= B) :
    g w = false := by
  cases e : g w with
  | false => rfl
  | true =>
    have k : upTo g B = true := (srch_iff g B).2 ⟨w, hw, e⟩
    rw [h] at k
    exact Bool.noConfusion k

theorem not_not' (b : Bool) : (!(!b)) = b := by cases b <;> rfl

theorem sim_iff (V : List (List Bool) -> Bool) (xs : List (List Bool)) : SimOf V xs = true <->
    Exists fun y : List Bool => y.length <= 1 * tot xs + 0 /\
      forall z1 : List Bool, z1.length <= 1 * tot (xs ++ [y]) + 0 ->
        forall z2 : List Bool, z2.length <= 1 * tot ((xs ++ [y]) ++ [z1]) + 0 ->
          V (((xs ++ [y]) ++ [z1]) ++ [z2]) = true := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · have hu : upTo (fun y => !(QZ (fun us => !(V us)) 1 0 xs y)) (1 * tot xs + 0) = true := by
      have h' : (!(!(upTo (fun y => !(QZ (fun us => !(V us)) 1 0 xs y)) (1 * tot xs + 0)))) = true := h
      rw [not_not'] at h'
      exact h'
    obtain ⟨y, hy, hq⟩ := (srch_iff _ _).1 hu
    have hq0 : QZ (fun us => !(V us)) 1 0 xs y = false := by
      cases e : QZ (fun us => !(V us)) 1 0 xs y with
      | false => rfl
      | true => rw [e] at hq; exact Bool.noConfusion hq
    refine ⟨y, hy, fun z1 hz1 z2 hz2 => ?_⟩
    have h1 := upTo_false _ _ hq0 z1 hz1
    have h2 := upTo_false _ _ h1 z2 hz2
    cases e : V (((xs ++ [y]) ++ [z1]) ++ [z2]) with
    | true => rfl
    | false =>
      have h2' : (!(V (((xs ++ [y]) ++ [z1]) ++ [z2]))) = false := h2
      rw [e] at h2'
      exact Bool.noConfusion h2'
  · obtain ⟨y, hy, hv⟩ := h
    show (!(LD (fun us => !(V us)) 1 0 1 0 xs)) = true
    cases e : LD (fun us => !(V us)) 1 0 1 0 xs with
    | false => rfl
    | true =>
      obtain ⟨z1, b1, z2, b2, v⟩ := (ld_iff _ 1 0 1 0 xs).1 e y hy
      have v' : (!(V (((xs ++ [y]) ++ [z1]) ++ [z2]))) = true := v
      rw [hv z1 b1 z2 b2] at v'
      exact Bool.noConfusion v'

theorem sim_pi2 (V : List (List Bool) -> Bool) (hV : DLINL V) : Pi2L DLINL (fun xs => !(SimOf V xs)) :=
  ⟨fun us => !(V us), 1, 0, 1, 0, dlinL_compl V hV, fun xs => by
    show (!(!(LD (fun us => !(V us)) 1 0 1 0 xs))) = true <-> _
    rw [not_not']
    exact ld_iff _ 1 0 1 0 xs⟩

end Found.Pnp1218

#print axioms Found.Pnp1218.upTo_false
#print axioms Found.Pnp1218.not_not'
#print axioms Found.Pnp1218.sim_iff
#print axioms Found.Pnp1218.sim_pi2
