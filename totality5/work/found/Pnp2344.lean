/-
  T330 piece 2344. found/Pnp2344 -- fragment runs in closed form (cell 3, step (S0'): the replay verifier is one
  concrete program with fixed register numbers; with the result of each fragment written as an explicit update of
  the start registers, reading a register of a later state is a computation).

  runs_pt: a run may end at any function that agrees pointwise. pt2, pt3: a register function that has the given
  values at two (three) registers and agrees with x elsewhere is the corresponding update of x. Closed forms:
  mvu_cl (Pnp2340), mvall_cl, mvu2_cl (Pnp2343), skip_cl (Pnp2341), skipn_cl (Pnp2342).
    * runs_pt, pt2, pt3, mvu_cl, mvall_cl, mvu2_cl, skip_cl, skipn_cl.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2343

namespace Found.Pnp2344

set_option autoImplicit false

open Found.Pnp20 (Ins upd upd_same upd_other revApp)
open Found.Pnp21 (Frag Runs)
open Found.Pnp238 (unC encI)
open Found.Pnp23 (tr)
open Found.Pnp2340 (mvuP mvu_run)
open Found.Pnp2343 (mvallP mvall_run mvu2P mvu2_run)
open Found.Pnp2341 (Rch skipP skC skip_run)
open Found.Pnp2342 (cat loopP skN skipn_run)

theorem runs_pt (prog : List Ins) (N o : Nat) (x : Nat -> List Bool) (pc : Nat) (y z : Nat -> List Bool)
    (h : Runs prog N o x pc y) (hp : forall i, y i = z i) : Runs prog N o x pc z :=
  And.intro h.1 (fun i => (h.2 i).trans (hp i))

theorem pt2 (y x : Nat -> List Bool) (C D : Nat) (c d : List Bool) (hc : y C = c) (hd : y D = d)
    (hk : forall i, Nat.beq i C = false -> Nat.beq i D = false -> y i = x i) :
    forall i, y i = upd (upd x C c) D d i := by
  intro i
  cases hD : Nat.beq i D with
  | true =>
    have e := Found.Pnp2.beq_eq i D hD
    subst e
    rw [upd_same]
    exact hd
  | false =>
    rw [upd_other _ D i d hD]
    cases hC : Nat.beq i C with
    | true =>
      have e := Found.Pnp2.beq_eq i C hC
      subst e
      rw [upd_same]
      exact hc
    | false =>
      rw [upd_other x C i c hC]
      exact hk i hC hD

theorem pt3 (y x : Nat -> List Bool) (C D E : Nat) (c d e : List Bool) (hc : y C = c) (hd : y D = d) (he : y E = e)
    (hk : forall i, Nat.beq i C = false -> Nat.beq i D = false -> Nat.beq i E = false -> y i = x i) :
    forall i, y i = upd (upd (upd x C c) D d) E e i := by
  intro i
  cases hE : Nat.beq i E with
  | true =>
    have q := Found.Pnp2.beq_eq i E hE
    subst q
    rw [upd_same]
    exact he
  | false =>
    rw [upd_other _ E i e hE]
    cases hD : Nat.beq i D with
    | true =>
      have q := Found.Pnp2.beq_eq i D hD
      subst q
      rw [upd_same]
      exact hd
    | false =>
      rw [upd_other _ D i d hD]
      cases hC : Nat.beq i C with
      | true =>
        have q := Found.Pnp2.beq_eq i C hC
        subst q
        rw [upd_same]
        exact hc
      | false =>
        rw [upd_other x C i c hC]
        exact hk i hC hD hE

theorem mvu_cl (prog : List Ins) (o C D : Nat) (hf : Frag prog o (mvuP C D)) (hCD : Nat.beq C D = false)
    (n : Nat) (c : List Bool) (x : Nat -> List Bool) (hc : x C = unC n ++ c) :
    Runs prog (3 * n + 2) o x (o + 4) (upd (upd x C c) D (revApp (unC n) (x D))) :=
  match mvu_run prog o C D hf hCD n c (x D) x hc rfl with
  | Exists.intro y hy => runs_pt prog _ o x _ y _ hy.1 (pt2 y x C D _ _ hy.2.1 hy.2.2.1 hy.2.2.2)

theorem mvall_cl (prog : List Ins) (o A B : Nat) (hf : Frag prog o (mvallP A B)) (hAB : Nat.beq A B = false)
    (x : Nat -> List Bool) :
    Runs prog (3 * (x A).length + 1) o x (o + 5) (upd (upd x A []) B (revApp (x A) (x B))) :=
  match mvall_run prog o A B hf hAB (x A) (x B) x rfl rfl with
  | Exists.intro y hy => runs_pt prog _ o x _ y _ hy.1 (pt2 y x A B _ _ hy.2.1 hy.2.2.1 hy.2.2.2)

theorem mvu2_cl (prog : List Ins) (o C D E : Nat) (hf : Frag prog o (mvu2P C D E)) (hCD : Nat.beq C D = false)
    (hCE : Nat.beq C E = false) (hDE : Nat.beq D E = false) (n : Nat) (c : List Bool) (x : Nat -> List Bool)
    (hc : x C = unC n ++ c) :
    Runs prog (4 * n + 3) o x (o + 6) (upd (upd (upd x C c) D (revApp (unC n) (x D))) E (revApp (unC n) (x E))) :=
  match mvu2_run prog o C D E hf hCD hCE hDE n c (x D) (x E) x hc rfl rfl with
  | Exists.intro y hy => runs_pt prog _ o x _ y _ hy.1 (pt3 y x C D E _ _ _ hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2)

theorem skip_cl (prog : List Ins) (o C D : Nat) (hf : Frag prog o (skipP C D)) (hCD : Nat.beq C D = false)
    (i : Ins) (c : List Bool) (x : Nat -> List Bool) (hc : x C = encI i ++ c) :
    Runs prog (skC i) o x (o + 38) (upd (upd x C c) D (revApp (encI i) (x D))) :=
  match skip_run prog o C D hf hCD i c (x D) x hc rfl with
  | Exists.intro y hy => runs_pt prog _ o x _ y _ hy.1 (pt2 y x C D _ _ hy.2.1 hy.2.2.1 hy.2.2.2)

theorem skipn_cl (prog : List Ins) (o K C D : Nat) (hf : Frag prog o (loopP K C D)) (hCD : Nat.beq C D = false)
    (hKC : Nat.beq K C = false) (hKD : Nat.beq K D = false) (p1 : List Ins) (c : List Bool) (x : Nat -> List Bool)
    (hk : x K = tr p1.length) (hc : x C = cat p1 ++ c) :
    Runs prog (skN p1) o x (o + 40) (upd (upd (upd x C c) D (revApp (cat p1) (x D))) K []) :=
  match skipn_run prog o K C D hf hCD hKC hKD p1 c (x D) x hk hc rfl with
  | Exists.intro y hy => runs_pt prog _ o x _ y _ hy.1 (pt3 y x C D K _ _ _ hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2)

end Found.Pnp2344
#print axioms Found.Pnp2344.runs_pt
#print axioms Found.Pnp2344.pt2
#print axioms Found.Pnp2344.pt3
#print axioms Found.Pnp2344.mvu_cl
#print axioms Found.Pnp2344.mvall_cl
#print axioms Found.Pnp2344.mvu2_cl
#print axioms Found.Pnp2344.skip_cl
#print axioms Found.Pnp2344.skipn_cl
