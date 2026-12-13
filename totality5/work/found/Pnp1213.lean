/-
  T330 piece 1213. found/Pnp1213 -- the normal form with a register-free header (route (a)-2, PNP_MAP
  note 91 progress 21, step (v-3), fix A: nf0 P' replaces the header reads of nf by jmp 1 and jmp 2 and
  adds an unreached jmp 5 after the body, so that its start width is again wN P' (wOf_nf0) while it
  reads only the registers of P'; the two programs make the same step at every pc of nf (istep_nf0),
  so a run of nf that ends inside nf is a run of nf0 (irun_nf0)).

  nf0; len_app1, sumT_app1, e_w, wOf_nf0, inth_app_lt, rdx_same, istep_nf0, len_nf, irun_nf0.
    * nf0; len_app1, sumT_app1, e_w, wOf_nf0, inth_app_lt, rdx_same, istep_nf0, len_nf, irun_nf0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1211
import found.Pnp1203
import lib.Semi

namespace Found.Pnp1213

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI istep irun strAt binV)
open Found.Pnp817 (sumT tgS wOf)
open Found.Pnp1193 (nf)
open Found.Pnp1211 (wN)

/-- The header reads replaced by jumps, and one unreached jump after the body. -/
def nf0 (P' : List IIns) : List IIns := .base (.jmp 1) :: .base (.jmp 2) :: (P' ++ [.base (.jmp 5)])

theorem len_app1 (j : IIns) : forall P' : List IIns, (P' ++ [j]).length = P'.length + 1
  | [] => rfl
  | _ :: p => by
    show (p ++ [j]).length + 1 = p.length + 1 + 1
    rw [len_app1 j p]

theorem sumT_app1 (j : IIns) : forall P' : List IIns, sumT (P' ++ [j]) = sumT P' + tgS j
  | [] => (Nat.zero_add _).symm
  | i :: p => by
    show tgS i + sumT (p ++ [j]) = tgS i + sumT p + tgS j
    rw [sumT_app1 j p, Nat.add_assoc]

theorem e_w (L S : Nat) : (L + 1 + 2) + (1 + (2 + (S + 5))) + 0 = (L + 2) + (3 + (6 + S)) + 0 := by lib_nat

theorem wOf_nf0 (P' : List IIns) : wOf (nf0 P') (Cfg.mk 0 (fun _ => [])) = wN P' := by
  show ((P' ++ [IIns.base (.jmp 5)]).length + 1 + 1) + (1 + (2 + sumT (P' ++ [IIns.base (.jmp 5)]))) + 0 = wN P'
  rw [len_app1, sumT_app1]
  exact e_w P'.length (sumT P')

theorem inth_app_lt (j : IIns) : forall (P' : List IIns) (n : Nat), n < P'.length -> inthI (P' ++ [j]) n = inthI P' n
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: p, n + 1, h => inth_app_lt j p n (Nat.lt_of_succ_lt_succ h)

theorem rdx_same (xs : List (List Bool)) (c : Cfg) (k i e : Nat) :
    Found.Pnp774.iexec xs c (some (.rdx k i e e e)) = Cfg.mk e c.regs := by
  show (match strAt xs k (binV (c.regs i)) with
    | none => Cfg.mk e c.regs | some false => Cfg.mk e c.regs | some true => Cfg.mk e c.regs) = _
  cases strAt xs k (binV (c.regs i)) with
  | none => rfl
  | some b => cases b <;> rfl

/-- The same step at every pc of nf. -/
theorem istep_nf0 (xs : List (List Bool)) (w K a c0 : Nat) (P' : List IIns) (c : Cfg)
    (h : c.pc < P'.length + 2) : istep xs (nf w K a c0 P') c = istep xs (nf0 P') c := by
  cases c with
  | mk pc x =>
    cases pc with
    | zero => exact rdx_same xs _ w K 1
    | succ p =>
      cases p with
      | zero => exact rdx_same xs _ a c0 2
      | succ n =>
        show Found.Pnp774.iexec xs _ (inthI P' n) = Found.Pnp774.iexec xs _ (inthI (P' ++ [IIns.base (.jmp 5)]) n)
        rw [inth_app_lt _ P' n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))]

theorem len_nf (w K a c0 : Nat) (P' : List IIns) : (nf w K a c0 P').length = P'.length + 2 := rfl

/-- A run of nf that ends inside nf is a run of nf0. -/
theorem irun_nf0 (xs : List (List Bool)) (w K a c0 : Nat) (P' : List IIns) :
    forall (n : Nat) (c : Cfg), (irun xs (nf w K a c0 P') n c).pc < P'.length + 2 ->
      irun xs (nf0 P') n c = irun xs (nf w K a c0 P') n c
  | 0, _, _ => rfl
  | n + 1, c, h => by
    have hc : c.pc < P'.length + 2 := by
      cases Nat.lt_or_ge c.pc (P'.length + 2) with
      | inl l => exact l
      | inr g =>
        have st := Found.Pnp1203.halt_stay xs (nf w K a c0 P') c g (n + 1)
        rw [st] at h
        exact absurd h (Nat.not_lt_of_ge g)
    show irun xs (nf0 P') n (istep xs (nf0 P') c) = irun xs (nf w K a c0 P') n (istep xs (nf w K a c0 P') c)
    rw [<- istep_nf0 xs w K a c0 P' c hc]
    exact irun_nf0 xs w K a c0 P' n _ h

end Found.Pnp1213

#print axioms Found.Pnp1213.len_app1
#print axioms Found.Pnp1213.sumT_app1
#print axioms Found.Pnp1213.e_w
#print axioms Found.Pnp1213.wOf_nf0
#print axioms Found.Pnp1213.inth_app_lt
#print axioms Found.Pnp1213.rdx_same
#print axioms Found.Pnp1213.istep_nf0
#print axioms Found.Pnp1213.len_nf
#print axioms Found.Pnp1213.irun_nf0
