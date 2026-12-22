/-
  T330 piece 2543. found/Pnp2543 -- chain 6-7, RedPP step 5e: P/poly is closed under template projections.
  A template T (each entry a constant inl b or an input bit inr j) turns x into fill (asg x) T (LibAccBinCnf.fill).
  Substituting, in a circuit for L at length |T|, every input variable i by the formula tv T i (the constant, the
  variable x_j, or false beyond T) keeps the gate count (size_subT) and runs on x as the old circuit on the filled
  template (acc_subT). So if L is in InPpoly and |T n| <= q(n), then x |-> L (fill (asg x) (T |x|)) is in InPpoly
  (ppoly_tmpl). With Pnp2539.wl_fill and Pnp2541 this carries circuits for Sig3Lang to circuits for the language.
    * tvS, tv, ev_tv, subT, ev_subT, gates_tv, gates_subT, acc_subT, size_subT, len_fill, ppoly_tmpl.
  CIC dependence: none.
-/
import found.Pnp2521
import found.Pnp2533
namespace Found.Pnp2543
set_option autoImplicit false
open Found.Pnp3 (PE pe pe_mono pe_comp comp)
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV accC evalC sizeC InPpoly)
open Found.Pnp191 (asg)
open LibAccBinCnf (fillB fill)

/-- The input bit i of the filled template, as a formula over x. -/
def tvS : Sum Bool Nat -> FmV (Sum Nat Nat)
  | .inl b => .cst b
  | .inr j => .var (.inl j)

def tv : List (Sum Bool Nat) -> Nat -> FmV (Sum Nat Nat)
  | [], _ => .cst false
  | s :: _, 0 => tvS s
  | _ :: T, i + 1 => tv T i

theorem ev_tv (x vs : List Bool) : forall (T : List (Sum Bool Nat)) (i : Nat),
    evV (rdV (asg x) vs) (tv T i) = asg (fill (asg x) T) i
  | [], _ => rfl
  | s :: _, 0 => by cases s <;> rfl
  | _ :: T, i + 1 => ev_tv x vs T i

def subT (T : List (Sum Bool Nat)) : FmV (Sum Nat Nat) -> FmV (Sum Nat Nat)
  | .var (.inl i) => tv T i
  | .var (.inr w) => .var (.inr w)
  | .cst c => .cst c
  | .neg f => .neg (subT T f)
  | .and f g => .and (subT T f) (subT T g)
  | .or f g => .or (subT T f) (subT T g)

theorem ev_subT (x vs : List Bool) (T : List (Sum Bool Nat)) : forall g : FmV (Sum Nat Nat),
    evV (rdV (asg x) vs) (subT T g) = evV (rdV (asg (fill (asg x) T)) vs) g
  | .var (.inl i) => ev_tv x vs T i
  | .var (.inr _) => rfl
  | .cst _ => rfl
  | .neg f => by
    show (!evV (rdV (asg x) vs) (subT T f)) = !evV (rdV (asg (fill (asg x) T)) vs) f
    rw [ev_subT x vs T f]
  | .and f g => by
    show (evV (rdV (asg x) vs) (subT T f) && evV (rdV (asg x) vs) (subT T g)) =
      (evV (rdV (asg (fill (asg x) T)) vs) f && evV (rdV (asg (fill (asg x) T)) vs) g)
    rw [ev_subT x vs T f, ev_subT x vs T g]
  | .or f g => by
    show (evV (rdV (asg x) vs) (subT T f) || evV (rdV (asg x) vs) (subT T g)) =
      (evV (rdV (asg (fill (asg x) T)) vs) f || evV (rdV (asg (fill (asg x) T)) vs) g)
    rw [ev_subT x vs T f, ev_subT x vs T g]

theorem gates_tv : forall (T : List (Sum Bool Nat)) (i : Nat), gatesV (tv T i) = 0
  | [], _ => rfl
  | s :: _, 0 => by cases s <;> rfl
  | _ :: T, i + 1 => gates_tv T i

theorem gates_subT (T : List (Sum Bool Nat)) : forall g : FmV (Sum Nat Nat), gatesV (subT T g) = gatesV g
  | .var (.inl i) => gates_tv T i
  | .var (.inr _) => rfl
  | .cst _ => rfl
  | .neg f => gates_subT T f
  | .and f g => by
    show gatesV (subT T f) + gatesV (subT T g) + 1 = gatesV f + gatesV g + 1
    rw [gates_subT T f, gates_subT T g]
  | .or f g => by
    show gatesV (subT T f) + gatesV (subT T g) + 1 = gatesV f + gatesV g + 1
    rw [gates_subT T f, gates_subT T g]

theorem acc_subT (x : List Bool) (T : List (Sum Bool Nat)) : forall (C : Circ) (vs : List Bool),
    accC (asg x) vs (C.map (subT T)) = accC (asg (fill (asg x) T)) vs C
  | [], _ => rfl
  | g :: C, vs => by
    show accC (asg x) (vs ++ [evV (rdV (asg x) vs) (subT T g)]) (C.map (subT T)) =
      accC (asg (fill (asg x) T)) (vs ++ [evV (rdV (asg (fill (asg x) T)) vs) g]) C
    rw [ev_subT x vs T g, acc_subT x T C]

theorem size_subT (T : List (Sum Bool Nat)) : forall C : Circ, sizeC (C.map (subT T)) = sizeC C
  | [] => rfl
  | g :: C => by
    show gatesV (subT T g) + 1 + sizeC (C.map (subT T)) = gatesV g + 1 + sizeC C
    rw [gates_subT, size_subT T C]

theorem len_fill (x : Nat -> Bool) : forall T : List (Sum Bool Nat), (fill x T).length = T.length
  | [] => rfl
  | _ :: T => congrArg Nat.succ (len_fill x T)

/-- **P/poly is closed under polynomially long template projections.** -/
theorem ppoly_tmpl (L : List Bool -> Bool) (T : Nat -> List (Sum Bool Nat)) (q : PE)
    (hq : forall n, (T n).length <= pe q n) (h : InPpoly L) :
    InPpoly (fun x => L (fill (asg x) (T x.length))) := by
  have ⟨e, hf⟩ := h
  refine ⟨comp e q, fun n => ?_⟩
  have ⟨C, o, hs, hv⟩ := hf (T n).length
  refine ⟨C.map (subT (T n)), o, ?_, ?_⟩
  · rw [size_subT, pe_comp]
    exact Nat.le_trans hs (pe_mono _ _ (hq n) e)
  · intro x hx
    show rdW (accC (asg x) [] (C.map (subT (T n)))) o = L (fill (asg x) (T x.length))
    rw [acc_subT, hx]
    exact hv _ (len_fill _ _)

end Found.Pnp2543

#print axioms Found.Pnp2543.ev_tv
#print axioms Found.Pnp2543.ev_subT
#print axioms Found.Pnp2543.gates_tv
#print axioms Found.Pnp2543.gates_subT
#print axioms Found.Pnp2543.acc_subT
#print axioms Found.Pnp2543.size_subT
#print axioms Found.Pnp2543.len_fill
#print axioms Found.Pnp2543.ppoly_tmpl
