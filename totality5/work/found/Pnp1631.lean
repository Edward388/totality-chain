/-
  T330 piece 1631. found/Pnp1631 -- a run has one end (route (a)-2, PNP_MAP note 91 progress 273): two
  runs of the same program from the same start that both end at pcs outside the program end at the same
  pc with the same registers (iruns_det): the longer run is the shorter one followed by steps from a
  halted configuration, which stays (irun_halt, Pnp778). So a checker run that reaches an accept exit
  does not reach a reject exit when both exits lie outside the program.

  le_dest, det_le, iruns_det.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp799
import found.Pnp778

namespace Found.Pnp1631

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns irun)
open Found.Pnp799 (IRuns)

theorem le_dest : forall (a b : Nat), a <= b -> Exists fun d => b = a + d
  | 0, b, _ => ⟨b, (Nat.zero_add b).symm⟩
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => by
    obtain ⟨d, e⟩ := le_dest a b (Nat.le_of_succ_le_succ h)
    exact ⟨d, by rw [e, Nat.succ_add]⟩

theorem det_le (xs : List (List Bool)) (q : List IIns) (n1 n2 o E1 E2 : Nat) (x y1 y2 : Nat -> List Bool)
    (h1 : IRuns xs q n1 o x E1 y1) (h2 : IRuns xs q n2 o x E2 y2) (hl : q.length <= E1) (hn : n1 <= n2) :
    E1 = E2 /\ forall i, y1 i = y2 i := by
  obtain ⟨d, e⟩ := le_dest n1 n2 hn
  have st : irun xs q n2 (Cfg.mk o x) = irun xs q n1 (Cfg.mk o x) := by
    rw [e, Found.Pnp778.irun_add xs q n1 d (Cfg.mk o x)]
    exact Found.Pnp778.irun_halt xs q d _ (by rw [h1.1]; exact hl)
  refine ⟨h1.1.symm.trans (by rw [<- st]; exact h2.1), fun i => (h1.2 i).symm.trans ?_⟩
  rw [<- st]; exact h2.2 i

theorem iruns_det (xs : List (List Bool)) (q : List IIns) (n1 n2 o E1 E2 : Nat) (x y1 y2 : Nat -> List Bool)
    (h1 : IRuns xs q n1 o x E1 y1) (h2 : IRuns xs q n2 o x E2 y2) (hl1 : q.length <= E1) (hl2 : q.length <= E2) :
    E1 = E2 /\ forall i, y1 i = y2 i := by
  cases Nat.le_total n1 n2 with
  | inl a => exact det_le xs q n1 n2 o E1 E2 x y1 y2 h1 h2 hl1 a
  | inr a =>
    obtain ⟨e, f⟩ := det_le xs q n2 n1 o E2 E1 x y2 y1 h2 h1 hl2 a
    exact ⟨e.symm, fun i => (f i).symm⟩

end Found.Pnp1631

#print axioms Found.Pnp1631.le_dest
#print axioms Found.Pnp1631.det_le
#print axioms Found.Pnp1631.iruns_det
