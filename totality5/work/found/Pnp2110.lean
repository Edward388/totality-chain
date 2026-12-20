/-
  T330 piece 2110. found/Pnp2110 -- a front branch before the checker (route (a)-2, concrete checker H10
  step (v), part (E6)): a halted machine stays put (irun_halt), and runs read the inputs only through
  rdx, so two input lists that agree on every string the program reads give the same run (irun_congr).
  front_acc: if a front branch, started at oF, either reaches the old entry oH with the start registers
  (when its test passes) or a halting reject pc Er (when it fails), then an accepting run from oF that
  halts at a pc other than Er shows the test passes and gives an accepting run of the old checker from oH.

  irun_halt, irun_congr, iruns_congr, front_acc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1865
import found.Pnp2092

namespace Found.Pnp2110

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI iexec istep irun strAt)
open Found.Pnp799 (IRuns irun_add')

theorem irun_halt (xs : List (List Bool)) (q : List IIns) : forall (n : Nat) (c : Cfg), inthI q c.pc = none -> irun xs q n c = c
  | 0, _, _ => rfl
  | n + 1, c, h => by
    have e : istep xs q c = c := by
      show iexec xs c (inthI q c.pc) = c
      rw [h]
      rfl
    show irun xs q n (istep xs q c) = c
    rw [e]
    exact irun_halt xs q n c h

theorem istep_congr (q : List IIns) (xs xs' : List (List Bool)) (h : Found.Pnp1860.RdK q xs xs') (c : Cfg) :
    istep xs q c = istep xs' q c := by
  show iexec xs c (inthI q c.pc) = iexec xs' c (inthI q c.pc)
  cases e : inthI q c.pc with
  | none => rfl
  | some ins =>
    cases ins with
    | base _ => rfl
    | rdx k i ee z o =>
      show (match strAt xs k (Found.Pnp774.binV (c.regs i)) with
        | none => Cfg.mk ee c.regs
        | some false => Cfg.mk z c.regs
        | some true => Cfg.mk o c.regs) = (match strAt xs' k (Found.Pnp774.binV (c.regs i)) with
        | none => Cfg.mk ee c.regs
        | some false => Cfg.mk z c.regs
        | some true => Cfg.mk o c.regs)
      rw [h c.pc k i ee z o e (Found.Pnp774.binV (c.regs i))]

theorem irun_congr (q : List IIns) (xs xs' : List (List Bool)) (h : Found.Pnp1860.RdK q xs xs') :
    forall (t : Nat) (c : Cfg), irun xs q t c = irun xs' q t c
  | 0, _ => rfl
  | t + 1, c => by
    show irun xs q t (istep xs q c) = irun xs' q t (istep xs' q c)
    rw [istep_congr q xs xs' h c]
    exact irun_congr q xs xs' h t (istep xs' q c)

theorem iruns_congr (q : List IIns) (xs xs' : List (List Bool)) (h : Found.Pnp1860.RdK q xs xs') (n o : Nat)
    (x : Nat -> List Bool) (o' : Nat) (y : Nat -> List Bool) (hr : IRuns xs q n o x o' y) : IRuns xs' q n o x o' y := by
  show (irun xs' q n (Cfg.mk o x)).pc = o' /\ forall i, (irun xs' q n (Cfg.mk o x)).regs i = y i
  rw [<- irun_congr q xs xs' h n (Cfg.mk o x)]
  exact hr

theorem front_acc (xs : List (List Bool)) (q : List IIns) (oF oH Er : Nat) (x0 : Nat -> List Bool) (chk : Bool)
    (hHq : Not (inthI q oH = none)) (hEr : inthI q Er = none)
    (hT : chk = true -> Exists fun n => irun xs q n (Cfg.mk oF x0) = Cfg.mk oH x0)
    (hF : chk = false -> Exists fun n => Exists fun y : Nat -> List Bool => irun xs q n (Cfg.mk oF x0) = Cfg.mk Er y)
    (Nr Eacc : Nat) (ya : Nat -> List Bool) (hR : IRuns xs q Nr oF x0 Eacc ya) (hE : inthI q Eacc = none)
    (hne : Not (Eacc = Er)) :
    chk = true /\ Exists fun Nr' => IRuns xs q Nr' oH x0 Eacc ya := by
  have hH : inthI q (irun xs q Nr (Cfg.mk oF x0)).pc = none := by rw [hR.1]; exact hE
  cases c : chk with
  | false =>
    obtain ⟨n, y, hn⟩ := hF c
    have a1 : irun xs q (n + Nr) (Cfg.mk oF x0) = Cfg.mk Er y := by
      rw [irun_add', hn]
      exact irun_halt xs q Nr (Cfg.mk Er y) hEr
    have a2 : irun xs q (n + Nr) (Cfg.mk oF x0) = irun xs q Nr (Cfg.mk oF x0) := by
      rw [Nat.add_comm n Nr, irun_add']
      exact irun_halt xs q n _ hH
    have a3 : Eacc = Er := by
      rw [<- hR.1, <- a2, a1]
    exact absurd a3 hne
  | true =>
    refine ⟨rfl, ?_⟩
    obtain ⟨n, hn⟩ := hT c
    cases Found.Pnp2092.lt_or_ge' Nr n with
    | inl hlt =>
      obtain ⟨d, hd⟩ := Found.Pnp2092.ex_add hlt
      have hd' : n = Nr + (d + 1) := by rw [hd, Nat.succ_add]; rfl
      have a2 : irun xs q n (Cfg.mk oF x0) = irun xs q Nr (Cfg.mk oF x0) := by
        rw [hd', irun_add']
        exact irun_halt xs q (d + 1) _ hH
      have a3 : inthI q oH = none := by
        have p : (irun xs q n (Cfg.mk oF x0)).pc = oH := by rw [hn]
        rw [<- p, a2]
        exact hH
      exact absurd a3 hHq
    | inr hge =>
      obtain ⟨d, hd⟩ := Found.Pnp2092.ex_add hge
      refine ⟨d, ?_⟩
      show (irun xs q d (Cfg.mk oH x0)).pc = Eacc /\ forall i, (irun xs q d (Cfg.mk oH x0)).regs i = ya i
      rw [<- hn, <- irun_add', <- hd]
      exact hR

end Found.Pnp2110

#print axioms Found.Pnp2110.irun_halt
#print axioms Found.Pnp2110.istep_congr
#print axioms Found.Pnp2110.irun_congr
#print axioms Found.Pnp2110.iruns_congr
#print axioms Found.Pnp2110.front_acc
