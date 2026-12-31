/-
  T330 piece 3587. found/Pnp3587 -- H67 route (i), step 8f-6j: the called programs may be taken closed.
  A program F that computes h on a domain (CompRMD, Pnp3352) runs inside F and ends at pc |F|. Clamping every jump
  target of F at |F| (Pnp289.clampP) does not change such runs (Pnp289.clamp_runs, clamp_inside), keeps the length and
  the registers (maxR_clamp), and gives a program all of whose jump targets are at most its length (Pnp2429
  clamp_closed). So every called program of the decider may be replaced by a closed one with the same bounds
  (comp_clamp), which is what the closedness of the whole decider needs.
    * maxR_clamp, len_clamp, comp_clamp, closed_clamp.
  CIC dependence: none.
-/
import found.Pnp3352
import found.Pnp2429
namespace Found.Pnp3587
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp21 (Runs)
open Found.Pnp59 (inpR)
open Found.Owf127 (maxR regI)
open Found.Pnp289 (clampP clampI)
open Found.Pnp3352 (CompRMD)
open Found.Pnp2367 (closedB)

theorem regI_clamp (n : Nat) (i : Ins) : regI (clampI n i) = regI i := by
  cases i <;> rfl

/-- **clamping keeps the largest register.** -/
theorem maxR_clamp (n : Nat) : forall P : List Ins, maxR (clampP n P) = maxR P
  | [] => rfl
  | i :: P => by
    show Found.Owf126.selN (Nat.ble (regI (clampI n i)) (maxR (clampP n P))) (maxR (clampP n P)) (regI (clampI n i)) =
      Found.Owf126.selN (Nat.ble (regI i) (maxR P)) (maxR P) (regI i)
    rw [maxR_clamp n P, regI_clamp n i]

/-- **clamping keeps the length.** -/
theorem len_clamp (n : Nat) (P : List Ins) : (clampP n P).length = P.length :=
  Found.Pnp289.len_map _ P

/-- **a program computing h may be clamped at its length.** -/
theorem comp_clamp (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (c : CompRMD P F e h) :
    CompRMD P (clampP F.length F) e h := fun z hz =>
  match c z hz with
  | Exists.intro N (Exists.intro y (And.intro hN (And.intro hr (And.intro hin hy)))) =>
    Exists.intro N (Exists.intro y (And.intro hN (And.intro (Found.Pnp289.clamp_runs F N (inpR z) y hr hin)
      (And.intro (Found.Pnp289.clamp_inside F N (inpR z) y hr hin) hy))))

/-- **the clamped program is closed at its length.** -/
theorem closed_clamp (F : List Ins) : closedB (clampP F.length F).length (clampP F.length F) = true := by
  rw [len_clamp]
  exact Found.Pnp2429.clamp_closed F.length F

end Found.Pnp3587

#print axioms Found.Pnp3587.regI_clamp
#print axioms Found.Pnp3587.maxR_clamp
#print axioms Found.Pnp3587.len_clamp
#print axioms Found.Pnp3587.comp_clamp
#print axioms Found.Pnp3587.closed_clamp
