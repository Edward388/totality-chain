/-
  lang/HenselIter — the iterated degree-preserving Hensel lifting with a non-unit Bézout constant (LGL P2d-0, T4,
  Tr23f-3b). In R[x] (polRing over a coefficient ring R with a zero test), fix polynomials a, b, t, constants c, l, H
  and put m = c l. A state s = (g1, G2, e, f, d) satisfies Inv Q s when
      g = G1 G2 + (c Q m) e + H f,     a G1 + b G2 = c + m d + H t,     G1 = g1 ++ [1],  g1.length = r.
  The step stp Q (explicit, no choice) divides b e by G1 (lang/MonicDiv): b e = q G1 + ρ, and puts
      G1' = G1 + (Q m) ρ,   G2' = G2 + (Q m) W   (W = a e + q G2),
      e' = − d e − Q ρ W,   f' = f − (Q m) t e,   d' = d + Q (a ρ + b W).
  Then Inv (Q l) (stp Q s) (inv_step): the Bézout identity keeps the same a, b and constant c, and the error gains
  the factor l. Hence the explicit sequence seqH, with Q_k = Q0 l^k, satisfies Inv Q_k at every k (hensel_iter),
  and consecutive first factors differ by (Q_k m) ρ_k coefficientwise (seq_g1).
    bez_alg       the Bézout update as a ring identity
    stp, seqH     the step and the sequence
    Inv           the invariant
    inv_step, inv_congr, hensel_iter, seq_g1
  Lean 4 core plus lang/HenselDisc; proofs by hand (lib_ring), no axioms.
-/
import lang.HenselDisc

namespace HenselIter

open DetChain LibRing
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal mulR)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val)
open HenselDeg (mk_add mk_mul mk_scal mk_cmul len_scal len_addR addR_monic)

/-- **the Bézout update** in any commutative ring. -/
theorem bez_alg {S : Type} (K : CRing S) (A B X1 X2 C CQ CM CH D T P Rh W : S) (hP : P = K.mul CQ CM)
    (hb : K.add (K.mul A X1) (K.mul B X2) = K.add C (K.add (K.mul CM D) (K.mul CH T))) :
    K.add (K.mul A (K.add X1 (K.mul P Rh))) (K.mul B (K.add X2 (K.mul P W)))
      = K.add C (K.add (K.mul CM (K.add D (K.mul CQ (K.add (K.mul A Rh) (K.mul B W))))) (K.mul CH T)) := by
  subst hP
  calc _ = K.add (K.add (K.mul A X1) (K.mul B X2)) (K.mul CM (K.mul CQ (K.add (K.mul A Rh) (K.mul B W)))) := by
          lib_ring
    _ = _ := by rw [hb]; lib_ring

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

/-- the quotient and remainder of b e by G1 = g1 ++ [1]. -/
def qr (b e : PolT K Z) (g1 : List R) : List R × List R :=
  MonicDiv.divM K g1 ((polRing K Z).mul b e).1

/-- W = a e + q G2. -/
def wP (a b : PolT K Z) (g1 : List R) (G2 e : PolT K Z) : PolT K Z :=
  (polRing K Z).add ((polRing K Z).mul a e) ((polRing K Z).mul (mk K Z (qr K Z b e g1).1) G2)

/-- **one step** (explicit). -/
def stp (a b t : PolT K Z) (c l Q : R) (s : List R × PolT K Z × PolT K Z × PolT K Z × PolT K Z) :
    List R × PolT K Z × PolT K Z × PolT K Z × PolT K Z :=
  (addR K s.1 (scal K (K.mul Q (K.mul c l)) (qr K Z b s.2.2.1 s.1).2),
   (polRing K Z).add s.2.1 ((polRing K Z).mul (mk K Z [K.mul Q (K.mul c l)]) (wP K Z a b s.1 s.2.1 s.2.2.1)),
   (polRing K Z).add ((polRing K Z).neg ((polRing K Z).mul s.2.2.2.2 s.2.2.1))
     ((polRing K Z).neg ((polRing K Z).mul (mk K Z [Q])
       ((polRing K Z).mul (mk K Z (qr K Z b s.2.2.1 s.1).2) (wP K Z a b s.1 s.2.1 s.2.2.1)))),
   (polRing K Z).add s.2.2.2.1
     ((polRing K Z).neg ((polRing K Z).mul (mk K Z [K.mul Q (K.mul c l)]) ((polRing K Z).mul t s.2.2.1))),
   (polRing K Z).add s.2.2.2.2 ((polRing K Z).mul (mk K Z [Q])
     ((polRing K Z).add ((polRing K Z).mul a (mk K Z (qr K Z b s.2.2.1 s.1).2))
       ((polRing K Z).mul b (wP K Z a b s.1 s.2.1 s.2.2.1)))))

/-- the invariant at scale Q. -/
def Inv (g : List R) (r : Nat) (a b t : PolT K Z) (c l H Q : R)
    (s : List R × PolT K Z × PolT K Z × PolT K Z × PolT K Z) : Prop :=
  mk K Z g = (polRing K Z).add ((polRing K Z).mul (mk K Z (s.1 ++ [K.one])) s.2.1)
      ((polRing K Z).add ((polRing K Z).mul (mk K Z [K.mul c (K.mul Q (K.mul c l))]) s.2.2.1)
        ((polRing K Z).mul (mk K Z [H]) s.2.2.2.1)) ∧
  (polRing K Z).add ((polRing K Z).mul a (mk K Z (s.1 ++ [K.one]))) ((polRing K Z).mul b s.2.1)
      = (polRing K Z).add (mk K Z [c]) ((polRing K Z).add ((polRing K Z).mul (mk K Z [K.mul c l]) s.2.2.2.2)
        ((polRing K Z).mul (mk K Z [H]) t)) ∧
  s.1.length = r

theorem inv_congr (g : List R) (r : Nat) (a b t : PolT K Z) (c l H Q Q' : R)
    (s : List R × PolT K Z × PolT K Z × PolT K Z × PolT K Z) (hQ : Q = Q') (h : Inv K Z g r a b t c l H Q s) :
    Inv K Z g r a b t c l H Q' s := hQ ▸ h

/-- **the step keeps the invariant**, gaining the factor l. -/
theorem inv_step (g : List R) (r : Nat) (a b t : PolT K Z) (c l H Q : R)
    (s : List R × PolT K Z × PolT K Z × PolT K Z × PolT K Z) (h : Inv K Z g r a b t c l H Q s) :
    Inv K Z g r a b t c l H (K.mul Q l) (stp K Z a b t c l Q s) := by
  have hl : (scal K (K.mul Q (K.mul c l)) (qr K Z b s.2.2.1 s.1).2).length = s.1.length := by
    rw [len_scal]; exact MonicDiv.divM_len K s.1 _
  have hG1 : mk K Z ((stp K Z a b t c l Q s).1 ++ [K.one])
      = (polRing K Z).add (mk K Z (s.1 ++ [K.one]))
        ((polRing K Z).mul (mk K Z [K.mul Q (K.mul c l)]) (mk K Z (qr K Z b s.2.2.1 s.1).2)) := by
    show mk K Z (addR K s.1 (scal K (K.mul Q (K.mul c l)) (qr K Z b s.2.2.1 s.1).2) ++ [K.one]) = _
    rw [← addR_monic K K.one s.1 _ hl, mk_add, mk_scal]
  have hd : (polRing K Z).mul b s.2.2.1
      = (polRing K Z).add ((polRing K Z).mul (mk K Z (qr K Z b s.2.2.1 s.1).1) (mk K Z (s.1 ++ [K.one])))
        (mk K Z (qr K Z b s.2.2.1 s.1).2) := by
    rw [← mk_val K Z ((polRing K Z).mul b s.2.2.1), ← mk_mul, ← mk_add]
    exact mk_eq K Z _ _ (MonicDiv.divM_ext K s.1 _)
  have hg : mk K Z g = (polRing K Z).add ((polRing K Z).mul (mk K Z (s.1 ++ [K.one])) s.2.1)
      ((polRing K Z).add ((polRing K Z).mul ((polRing K Z).mul (mk K Z [c]) (mk K Z [K.mul Q (K.mul c l)])) s.2.2.1)
        ((polRing K Z).mul (mk K Z [H]) s.2.2.2.1)) := by
    rw [← mk_cmul K Z c (K.mul Q (K.mul c l))]; exact h.1
  have key := HenselDisc.step_alg_c (polRing K Z) (mk K Z [c]) (mk K Z g) (mk K Z (s.1 ++ [K.one])) s.2.1 a b
    s.2.2.1 (mk K Z (qr K Z b s.2.2.1 s.1).1) (mk K Z (qr K Z b s.2.2.1 s.1).2) (mk K Z [Q]) (mk K Z [K.mul c l])
    (mk K Z [H]) s.2.2.2.1 s.2.2.2.2 t (mk K Z [K.mul Q (K.mul c l)])
    ((polRing K Z).mul (mk K Z [K.mul Q (K.mul c l)]) (mk K Z [K.mul c l]))
    (mk_cmul K Z Q (K.mul c l)) rfl hg h.2.1 hd
  have hP' : (polRing K Z).mul (mk K Z [K.mul Q (K.mul c l)]) (mk K Z [K.mul c l])
      = mk K Z [K.mul c (K.mul (K.mul Q l) (K.mul c l))] := by
    rw [← mk_cmul K Z (K.mul Q (K.mul c l)) (K.mul c l)]
    have e : K.mul (K.mul Q (K.mul c l)) (K.mul c l) = K.mul c (K.mul (K.mul Q l) (K.mul c l)) := by lib_ring
    rw [e]
  refine ⟨?_, ?_, ?_⟩
  · rw [hG1]
    rw [hP'] at key
    exact key
  · rw [hG1]
    exact bez_alg (polRing K Z) a b (mk K Z (s.1 ++ [K.one])) s.2.1 (mk K Z [c]) (mk K Z [Q]) (mk K Z [K.mul c l])
      (mk K Z [H]) s.2.2.2.2 t (mk K Z [K.mul Q (K.mul c l)]) (mk K Z (qr K Z b s.2.2.1 s.1).2)
      (wP K Z a b s.1 s.2.1 s.2.2.1) (mk_cmul K Z Q (K.mul c l)) h.2.1
  · exact (len_addR K _ _ hl).trans h.2.2

/-- **the sequence**: Q_k = Q0 l^k. -/
def seqH (a b t : PolT K Z) (c l Q0 : R) (s0 : List R × PolT K Z × PolT K Z × PolT K Z × PolT K Z) :
    Nat → List R × PolT K Z × PolT K Z × PolT K Z × PolT K Z
  | 0 => s0
  | k + 1 => stp K Z a b t c l (K.mul Q0 (pw K l k)) (seqH a b t c l Q0 s0 k)

/-- **iterated Hensel lifting**: the invariant holds at scale Q0 l^k for every k. -/
theorem hensel_iter (g : List R) (r : Nat) (a b t : PolT K Z) (c l H Q0 : R)
    (s0 : List R × PolT K Z × PolT K Z × PolT K Z × PolT K Z) (h0 : Inv K Z g r a b t c l H (K.mul Q0 (pw K l 0)) s0) :
    ∀ k, Inv K Z g r a b t c l H (K.mul Q0 (pw K l k)) (seqH K Z a b t c l Q0 s0 k)
  | 0 => h0
  | k + 1 => by
    have e : K.mul (K.mul Q0 (pw K l k)) l = K.mul Q0 (pw K l (k + 1)) := by
      show _ = K.mul Q0 (K.mul (pw K l k) l); lib_ring
    exact inv_congr K Z g r a b t c l H _ _ _ e
      (inv_step K Z g r a b t c l H _ _ (hensel_iter g r a b t c l H Q0 s0 h0 k))

/-- consecutive first factors differ by (Q_k m) ρ_k. -/
theorem seq_g1 (a b t : PolT K Z) (c l Q0 : R) (s0 : List R × PolT K Z × PolT K Z × PolT K Z × PolT K Z) (k : Nat) :
    (seqH K Z a b t c l Q0 s0 (k + 1)).1
      = addR K (seqH K Z a b t c l Q0 s0 k).1 (scal K (K.mul (K.mul Q0 (pw K l k)) (K.mul c l))
          (qr K Z b (seqH K Z a b t c l Q0 s0 k).2.2.1 (seqH K Z a b t c l Q0 s0 k).1).2) := rfl

end

end HenselIter

#print axioms HenselIter.bez_alg
#print axioms HenselIter.qr
#print axioms HenselIter.wP
#print axioms HenselIter.stp
#print axioms HenselIter.Inv
#print axioms HenselIter.inv_congr
#print axioms HenselIter.inv_step
#print axioms HenselIter.seqH
#print axioms HenselIter.hensel_iter
#print axioms HenselIter.seq_g1
