/-
  lang/HenselDeg — the degree-preserving Hensel step (P2d-0.c2'). In the polynomial ring S = R[x] (found/Mot60,
  coefficient ring R with a zero test), from
      g = G1 G2 + (Q m) e + H f,     a G1 + b G2 = 1 + m d + H t,     G1 = g1 ++ [1] monic of degree r,
  divide b e by G1 (lang/MonicDiv): b e = q G1 + ρ with ρ of r coefficients, and put
      G1' = G1 + (Q m) ρ,     G2' = G2 + (Q m)(a e + q G2)   (P = Q m, P' = Q m m).
  Then g = G1' G2' + (Q m m) e' + H f', and G1' = g1' ++ [1] with g1'.length = r: the first factor stays monic of
  degree r, as coefficient lists (no pointwise identities).
    step_alg          the identity in any commutative ring
    mul_single_ext    [c] · l = c · l (coefficientwise)
    mk_add, mk_mul, mk_scal, mk_cmul      mk is additive and multiplicative (raw lists → polRing)
    ext_of_mk         mk p = mk q ⇒ p, q coefficient-equal
    addR_monic, len_addR, len_scal        the shape g1 ++ [1] is kept
    deg_step          the step in polRing, with G1' = (addR g1 (scal (Q m) ρ)) ++ [1]
  Lean 4 core plus lang/MonicDiv and found/Mot60; proofs by hand (lib_ring), no axioms.
-/
import lang.MonicDiv
import found.Mot60

namespace HenselDeg

open DetChain LibRing
open Found.Mot57 (coef Ext ext_symm ext_trans ext_refl)
open Found.Mot58 (addR scal mulR coef_add add_congr mul_congr_l mul_congr_r)
open Found.Mot60 (ZTest PolT mk polRing mk_eq ext_mk)

/-- **the degree-preserving step as a ring identity** (any commutative ring S), with P = CQ·CM and P' = P·CM. -/
theorem step_alg {S : Type} (K : CRing S) (G X1 X2 A B Ee Qq Rh CQ CM CH F D T P P' : S)
    (hP : P = K.mul CQ CM) (hP' : P' = K.mul P CM)
    (hg : G = K.add (K.mul X1 X2) (K.add (K.mul P Ee) (K.mul CH F)))
    (hb : K.add (K.mul A X1) (K.mul B X2) = K.add K.one (K.add (K.mul CM D) (K.mul CH T)))
    (hd : K.mul B Ee = K.add (K.mul Qq X1) Rh) :
    G = K.add (K.mul (K.add X1 (K.mul P Rh)) (K.add X2 (K.mul P (K.add (K.mul A Ee) (K.mul Qq X2)))))
        (K.add (K.mul P'
            (K.add (K.neg (K.mul D Ee)) (K.neg (K.mul CQ (K.mul Rh (K.add (K.mul A Ee) (K.mul Qq X2)))))))
          (K.mul CH (K.add F (K.neg (K.mul P (K.mul T Ee)))))) := by
  subst hP' hP
  have hR : Rh = sub K (K.mul B Ee) (K.mul Qq X1) := by rw [hd]; lib_ring
  rw [hg, hR]
  apply Eq.symm
  calc _ = K.add (K.add (K.mul X1 X2) (K.mul (K.mul CQ CM) (K.mul Ee (K.add (K.mul A X1) (K.mul B X2)))))
          (K.add (K.neg (K.mul (K.mul (K.mul CQ CM) CM) (K.mul D Ee)))
            (K.add (K.neg (K.mul (K.mul CQ CM) (K.mul CH (K.mul T Ee)))) (K.mul CH F))) := by lib_ring
    _ = _ := by rw [hb]; lib_ring

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

theorem mul_single_ext (c : R) (l : List R) : Ext K (mulR K [c] l) (scal K c l) := fun i => by
  show coef K (addR K (scal K c l) (K.zero :: mulR K [] l)) i = _
  rw [coef_add]
  cases i with
  | zero => show K.add (coef K (scal K c l) 0) K.zero = _; exact add_zero' K _
  | succ j => show K.add (coef K (scal K c l) (j + 1)) K.zero = _; exact add_zero' K _

theorem mk_add (p q : List R) : mk K Z (addR K p q) = (polRing K Z).add (mk K Z p) (mk K Z q) :=
  mk_eq K Z _ _ (add_congr K _ _ _ _ (ext_symm K _ _ (ext_mk K Z p)) (ext_symm K _ _ (ext_mk K Z q)))

theorem mk_mul (p q : List R) : mk K Z (mulR K p q) = (polRing K Z).mul (mk K Z p) (mk K Z q) :=
  mk_eq K Z _ _ (ext_trans K _ _ _ (mul_congr_l K q p (mk K Z p).1 (ext_symm K _ _ (ext_mk K Z p)))
    (mul_congr_r K q (mk K Z q).1 (ext_symm K _ _ (ext_mk K Z q)) (mk K Z p).1))

theorem mk_scal (c : R) (l : List R) : mk K Z (scal K c l) = (polRing K Z).mul (mk K Z [c]) (mk K Z l) :=
  (mk_eq K Z _ _ (ext_symm K _ _ (mul_single_ext K c l))).trans (mk_mul K Z [c] l)

theorem mk_cmul (x y : R) : mk K Z [K.mul x y] = (polRing K Z).mul (mk K Z [x]) (mk K Z [y]) :=
  mk_scal K Z x [y]

theorem ext_of_mk (p q : List R) (h : mk K Z p = mk K Z q) : Ext K p q :=
  ext_trans K _ _ _ (ext_symm K _ _ (ext_mk K Z p))
    (ext_trans K _ _ _ (fun i => congrArg (fun l : PolT K Z => coef K l.1 i) h) (ext_mk K Z q))

theorem len_scal (c : R) : ∀ l : List R, (scal K c l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_scal c l)

theorem len_addR : ∀ (g s : List R), s.length = g.length → (addR K g s).length = g.length
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], _ => rfl
  | _ :: g, _ :: s, h => congrArg Nat.succ (len_addR g s (Nat.succ.inj h))

/-- adding a list of r coefficients to g ++ [u] (g of length r) keeps the top coefficient u. -/
theorem addR_monic (u : R) : ∀ (g s : List R), s.length = g.length → addR K (g ++ [u]) s = addR K g s ++ [u]
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h.symm
  | x :: g, y :: s, h => by
    show K.add x y :: addR K (g ++ [u]) s = K.add x y :: (addR K g s ++ [u])
    rw [addR_monic u g s (Nat.succ.inj h)]

/-- **the degree-preserving Hensel step** in polRing: the new first factor is again g1' ++ [1] of the same
  length, and the error is divisible by Q m m (modulo H). -/
theorem deg_step (g g1 G2 a b e f d t : List R) (Q m H : R)
    (hg : mk K Z g = (polRing K Z).add ((polRing K Z).mul (mk K Z (g1 ++ [K.one])) (mk K Z G2))
      ((polRing K Z).add ((polRing K Z).mul (mk K Z [K.mul Q m]) (mk K Z e))
        ((polRing K Z).mul (mk K Z [H]) (mk K Z f))))
    (hb : (polRing K Z).add ((polRing K Z).mul (mk K Z a) (mk K Z (g1 ++ [K.one])))
        ((polRing K Z).mul (mk K Z b) (mk K Z G2))
      = (polRing K Z).add (polRing K Z).one ((polRing K Z).add ((polRing K Z).mul (mk K Z [m]) (mk K Z d))
        ((polRing K Z).mul (mk K Z [H]) (mk K Z t)))) :
    (addR K g1 (scal K (K.mul Q m) (MonicDiv.divM K g1 (mulR K b e)).2)).length = g1.length ∧
    Exists fun e' : PolT K Z => Exists fun f' : PolT K Z =>
      mk K Z g = (polRing K Z).add
        ((polRing K Z).mul (mk K Z (addR K g1 (scal K (K.mul Q m) (MonicDiv.divM K g1 (mulR K b e)).2) ++ [K.one]))
          (mk K Z (addR K G2 (scal K (K.mul Q m)
            (addR K (mulR K a e) (mulR K (MonicDiv.divM K g1 (mulR K b e)).1 G2))))))
        ((polRing K Z).add ((polRing K Z).mul (mk K Z [K.mul (K.mul Q m) m]) e')
          ((polRing K Z).mul (mk K Z [H]) f')) := by
  have hl : (scal K (K.mul Q m) (MonicDiv.divM K g1 (mulR K b e)).2).length = g1.length := by
    rw [len_scal]; exact MonicDiv.divM_len K g1 (mulR K b e)
  refine ⟨len_addR K _ _ hl, ?_⟩
  have hd : (polRing K Z).mul (mk K Z b) (mk K Z e)
      = (polRing K Z).add ((polRing K Z).mul (mk K Z (MonicDiv.divM K g1 (mulR K b e)).1) (mk K Z (g1 ++ [K.one])))
        (mk K Z (MonicDiv.divM K g1 (mulR K b e)).2) := by
    rw [← mk_mul, ← mk_mul, ← mk_add]
    exact mk_eq K Z _ _ (MonicDiv.divM_ext K g1 (mulR K b e))
  rw [← addR_monic K K.one g1 _ hl, mk_add, mk_add, mk_scal, mk_scal, mk_add, mk_mul, mk_mul]
  exact ⟨_, _, step_alg (polRing K Z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (mk_cmul K Z Q m) (mk_cmul K Z (K.mul Q m) m) hg hb hd⟩

end

end HenselDeg

#print axioms HenselDeg.step_alg
#print axioms HenselDeg.mul_single_ext
#print axioms HenselDeg.mk_add
#print axioms HenselDeg.mk_mul
#print axioms HenselDeg.mk_scal
#print axioms HenselDeg.mk_cmul
#print axioms HenselDeg.ext_of_mk
#print axioms HenselDeg.len_scal
#print axioms HenselDeg.len_addR
#print axioms HenselDeg.addR_monic
#print axioms HenselDeg.deg_step
