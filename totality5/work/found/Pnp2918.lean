/-
  T330 piece 2918. found/Pnp2918 -- cell 3, step C2e-3a: moving a register bit by bit.
  Two loops placed anywhere in a program, given by the instructions at o. mv1_run: pop r, push the bit on s, jump
  back (five instructions, 3 steps a bit) moves r onto s in reverse order, so s ends as revApp l (x s). mv2_run does
  the same onto two registers s and t at once (seven instructions, 4 steps a bit). These change the bit order of a
  word (least significant bit on top <-> most significant bit on top), which the long division of Pnp2916 needs.
    * ne_of_beq, mv1_run, mv2_run.
  CIC dependence: none.
-/
import found.Pnp2879
namespace Found.Pnp2918
set_option autoImplicit false
open Found.Pnp20 (Ins upd nthI revApp upd_same upd_other)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_pop0 run1I_pop1 run1I_popE run1I_push)

theorem ne_of_beq {a b : Nat} (h : Nat.beq a b = false) : Nat.beq b a = false := by
  cases e : Nat.beq b a with
  | false => rfl
  | true =>
    have q : b = a := Nat.eq_of_beq_eq_true e
    rw [q, Found.Pnp20.beq_refl'] at h
    exact Bool.noConfusion h

/-- **Moving r onto s, bit by bit (the order turns over).** -/
theorem mv1_run (P : List Ins) (o r s : Nat) (hrs : Nat.beq r s = false)
    (h0 : nthI P o = some (.pop r (o + 5) (o + 1) (o + 3))) (h1 : nthI P (o + 1) = some (.push s false))
    (h2 : nthI P (o + 2) = some (.jmp o)) (h3 : nthI P (o + 3) = some (.push s true))
    (h4 : nthI P (o + 4) = some (.jmp o)) :
    forall (l : List Bool) (x : Nat -> List Bool), x r = l ->
    Exists fun y : Nat -> List Bool => RunsI P (3 * l.length + 1) o x (o + 5) y /\ y r = [] /\
      y s = revApp l (x s) /\ (forall i, Nat.beq i r = false -> Nat.beq i s = false -> y i = x i)
  | [], x, hx => ⟨x, run1I_popE P o r (o + 5) (o + 1) (o + 3) h0 x hx, hx, rfl, fun _ _ _ => rfl⟩
  | c :: t, x, hx => by
    have hsr := ne_of_beq hrs
    let x1 := upd x r t
    have ⟨x3, s13, c3r, c3s, c3o⟩ : Exists fun x3 : Nat -> List Bool => RunsI P 3 o x o x3 /\ x3 r = t /\
        x3 s = c :: x s /\ (forall i, Nat.beq i r = false -> Nat.beq i s = false -> x3 i = x i) := by
      cases c with
      | false =>
        have s1 := run1I_pop0 P o r (o + 5) (o + 1) (o + 3) h0 x t hx
        have s2 := run1I_push P (o + 1) s false h1 x1
        have s3 := run1I_jmp P (o + 1 + 1) o h2 (upd x1 s (false :: x1 s))
        refine ⟨upd x1 s (false :: x1 s), runsI_seq _ 2 1 o (o + 1 + 1) o x _ _ (runsI_seq _ 1 1 o (o + 1) (o + 1 + 1) x x1 _ s1 s2) s3, ?_, ?_, ?_⟩
        · rw [upd_other _ s r _ hrs]; exact upd_same x r t
        · rw [upd_same]; show false :: upd x r t s = _; rw [upd_other x r s t hsr]
        · intro i ir is; rw [upd_other _ s i _ is]; exact upd_other x r i t ir
      | true =>
        have s1 := run1I_pop1 P o r (o + 5) (o + 1) (o + 3) h0 x t hx
        have s2 := run1I_push P (o + 3) s true h3 x1
        have s3 := run1I_jmp P (o + 3 + 1) o h4 (upd x1 s (true :: x1 s))
        refine ⟨upd x1 s (true :: x1 s), runsI_seq _ 2 1 o (o + 3 + 1) o x _ _ (runsI_seq _ 1 1 o (o + 3) (o + 3 + 1) x x1 _ s1 s2) s3, ?_, ?_, ?_⟩
        · rw [upd_other _ s r _ hrs]; exact upd_same x r t
        · rw [upd_same]; show true :: upd x r t s = _; rw [upd_other x r s t hsr]
        · intro i ir is; rw [upd_other _ s i _ is]; exact upd_other x r i t ir
    have ⟨y, q, yr, ys, yo⟩ := mv1_run P o r s hrs h0 h1 h2 h3 h4 t x3 c3r
    have all := runsI_seq _ 3 _ o o (o + 5) x x3 y s13 q
    have e : 3 + (3 * t.length + 1) = 3 * (t.length + 1) + 1 := by
      rw [Nat.left_distrib, Nat.mul_one, Nat.add_comm (3 * t.length) 3, ← Nat.add_assoc]
    rw [e] at all
    refine ⟨y, all, yr, ?_, fun i ir is => (yo i ir is).trans (c3o i ir is)⟩
    rw [ys, c3s]
    rfl

/-- **Moving r onto s and t at once.** -/
theorem mv2_run (P : List Ins) (o r s t : Nat) (hrs : Nat.beq r s = false) (hrt : Nat.beq r t = false)
    (hst : Nat.beq s t = false)
    (h0 : nthI P o = some (.pop r (o + 7) (o + 1) (o + 4))) (h1 : nthI P (o + 1) = some (.push s false))
    (h2 : nthI P (o + 2) = some (.push t false)) (h3 : nthI P (o + 3) = some (.jmp o))
    (h4 : nthI P (o + 4) = some (.push s true)) (h5 : nthI P (o + 5) = some (.push t true))
    (h6 : nthI P (o + 6) = some (.jmp o)) :
    forall (l : List Bool) (x : Nat -> List Bool), x r = l ->
    Exists fun y : Nat -> List Bool => RunsI P (4 * l.length + 1) o x (o + 7) y /\ y r = [] /\
      y s = revApp l (x s) /\ y t = revApp l (x t) /\
      (forall i, Nat.beq i r = false -> Nat.beq i s = false -> Nat.beq i t = false -> y i = x i)
  | [], x, hx => ⟨x, run1I_popE P o r (o + 7) (o + 1) (o + 4) h0 x hx, hx, rfl, rfl, fun _ _ _ _ => rfl⟩
  | c :: l, x, hx => by
    have hsr := ne_of_beq hrs
    have htr := ne_of_beq hrt
    have hts := ne_of_beq hst
    let x1 := upd x r l
    have ⟨x4, s14, c4r, c4s, c4t, c4o⟩ : Exists fun x4 : Nat -> List Bool => RunsI P 4 o x o x4 /\ x4 r = l /\
        x4 s = c :: x s /\ x4 t = c :: x t /\
        (forall i, Nat.beq i r = false -> Nat.beq i s = false -> Nat.beq i t = false -> x4 i = x i) := by
      cases c with
      | false =>
        have s1 := run1I_pop0 P o r (o + 7) (o + 1) (o + 4) h0 x l hx
        have s2 := run1I_push P (o + 1) s false h1 x1
        let x2 := upd x1 s (false :: x1 s)
        have s3 := run1I_push P (o + 1 + 1) t false h2 x2
        let x3 := upd x2 t (false :: x2 t)
        have s4 := run1I_jmp P (o + 1 + 1 + 1) o h3 x3
        refine ⟨x3, runsI_seq _ 3 1 o _ o x _ _ (runsI_seq _ 2 1 o _ _ x x2 _ (runsI_seq _ 1 1 o (o + 1) (o + 1 + 1) x x1 _ s1 s2) s3) s4, ?_, ?_, ?_, ?_⟩
        · show upd x2 t _ r = l
          rw [upd_other _ t r _ hrt]; show upd x1 s _ r = l; rw [upd_other _ s r _ hrs]; exact upd_same x r l
        · show upd x2 t _ s = _
          rw [upd_other _ t s _ hst]; show upd x1 s _ s = _; rw [upd_same]; show false :: upd x r l s = _; rw [upd_other x r s l hsr]
        · show upd x2 t _ t = _
          rw [upd_same]; show false :: upd x1 s _ t = _; rw [upd_other _ s t _ hts]; show false :: upd x r l t = _; rw [upd_other x r t l htr]
        · intro i ir is it
          show upd x2 t _ i = _
          rw [upd_other _ t i _ it]
          show upd x1 s _ i = _
          rw [upd_other _ s i _ is]; exact upd_other x r i l ir
      | true =>
        have s1 := run1I_pop1 P o r (o + 7) (o + 1) (o + 4) h0 x l hx
        have s2 := run1I_push P (o + 4) s true h4 x1
        let x2 := upd x1 s (true :: x1 s)
        have s3 := run1I_push P (o + 4 + 1) t true h5 x2
        let x3 := upd x2 t (true :: x2 t)
        have s4 := run1I_jmp P (o + 4 + 1 + 1) o h6 x3
        refine ⟨x3, runsI_seq _ 3 1 o _ o x _ _ (runsI_seq _ 2 1 o _ _ x x2 _ (runsI_seq _ 1 1 o (o + 4) (o + 4 + 1) x x1 _ s1 s2) s3) s4, ?_, ?_, ?_, ?_⟩
        · show upd x2 t _ r = l
          rw [upd_other _ t r _ hrt]; show upd x1 s _ r = l; rw [upd_other _ s r _ hrs]; exact upd_same x r l
        · show upd x2 t _ s = _
          rw [upd_other _ t s _ hst]; show upd x1 s _ s = _; rw [upd_same]; show true :: upd x r l s = _; rw [upd_other x r s l hsr]
        · show upd x2 t _ t = _
          rw [upd_same]; show true :: upd x1 s _ t = _; rw [upd_other _ s t _ hts]; show true :: upd x r l t = _; rw [upd_other x r t l htr]
        · intro i ir is it
          show upd x2 t _ i = _
          rw [upd_other _ t i _ it]
          show upd x1 s _ i = _
          rw [upd_other _ s i _ is]; exact upd_other x r i l ir
    have ⟨y, q, yr, ys, yt, yo⟩ := mv2_run P o r s t hrs hrt hst h0 h1 h2 h3 h4 h5 h6 l x4 c4r
    have all := runsI_seq _ 4 _ o o (o + 7) x x4 y s14 q
    have e : 4 + (4 * l.length + 1) = 4 * (l.length + 1) + 1 := by
      rw [Nat.left_distrib, Nat.mul_one, Nat.add_comm (4 * l.length) 4, ← Nat.add_assoc]
    rw [e] at all
    refine ⟨y, all, yr, ?_, ?_, fun i ir is it => (yo i ir is it).trans (c4o i ir is it)⟩
    · rw [ys, c4s]; rfl
    · rw [yt, c4t]; rfl

end Found.Pnp2918

#print axioms Found.Pnp2918.ne_of_beq
#print axioms Found.Pnp2918.mv1_run
#print axioms Found.Pnp2918.mv2_run
