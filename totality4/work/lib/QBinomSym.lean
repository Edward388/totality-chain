/-
  lib/QBinomSym.lean — T46 shared library (G918c): diagonal, second Pascal identity and symmetry of Gaussian binomials.

    gb_diag        [m; m]_x = 1
    pascal2        [j+d+1; j+1] = [j+d; j+1] + x^d·[j+d; j]
    gb_symm        [a+b; a] = [a+b; b]
  (The first Pascal identity [m+1; j+1] = x^{j+1}[m; j+1] + [m; j] is the definition of LibQBinom.gb.) Any commutative ring. No axioms.
-/
import lib.QBinom

namespace LibQBinomSym
open DetChain LibRing LibQBinom

variable {R : Type} (K : CRing R) (x : R)

theorem gb_diag : ∀ m, gb K x m m = K.one
  | 0 => rfl
  | m + 1 => by
    show K.add (K.mul (pw K x (m + 1)) (gb K x m (m + 1))) (gb K x m m) = K.one
    rw [gb_above K x m (m + 1) (Nat.lt_succ_self m), gb_diag m]; lib_ring

theorem gb_one_col : ∀ m, gb K x (m + 1) 1 = K.add (gb K x m 1) (pw K x m)
  | 0 => by
    show K.add (K.mul (pw K x 1) (gb K x 0 1)) (gb K x 0 0) = K.add (gb K x 0 1) K.one
    show K.add (K.mul (pw K x 1) K.zero) K.one = K.add K.zero K.one; lib_ring
  | m + 1 => by
    show K.add (K.mul (pw K x 1) (gb K x (m + 1) 1)) (gb K x (m + 1) 0)
      = K.add (K.add (K.mul (pw K x 1) (gb K x m 1)) (gb K x m 0)) (K.mul (pw K x m) x)
    rw [gb_one_col m, gb_zero_col, gb_zero_col]
    show K.add (K.mul (K.mul K.one x) (K.add (gb K x m 1) (pw K x m))) K.one
      = K.add (K.add (K.mul (K.mul K.one x) (gb K x m 1)) K.one) (K.mul (pw K x m) x)
    lib_ring

/-- **Second Pascal identity.** -/
theorem pascal2 : ∀ m j d, j + d = m → gb K x (m + 1) (j + 1) = K.add (gb K x m (j + 1)) (K.mul (pw K x d) (gb K x m j))
  | 0, 0, 0, _ => by
    show K.add (K.mul (pw K x 1) (gb K x 0 1)) (gb K x 0 0) = K.add (gb K x 0 1) (K.mul K.one (gb K x 0 0))
    show K.add (K.mul (pw K x 1) K.zero) K.one = K.add K.zero (K.mul K.one K.one); lib_ring
  | 0, 0, _ + 1, h => Nat.noConfusion h
  | 0, j + 1, d, h => Nat.noConfusion ((Nat.succ_add j d).symm.trans h)
  | m + 1, 0, d, h => by
    have hd : d = m + 1 := (Nat.zero_add d).symm.trans h
    subst hd
    rw [gb_one_col, gb_zero_col]
    show K.add (gb K x (m + 1) 1) (pw K x (m + 1)) = K.add (gb K x (m + 1) 1) (K.mul (pw K x (m + 1)) K.one)
    lib_ring
  | m + 1, j + 1, 0, h => by
    have hj : j = m := Nat.succ.inj h
    subst hj
    rw [gb_diag, gb_above K x (j + 1) (j + 2) (Nat.lt_succ_self _), gb_diag]
    show K.one = K.add K.zero (K.mul K.one K.one); lib_ring
  | m + 1, j + 1, d + 1, h => by
    have h1 : (j + 1) + d = m := Nat.succ.inj h
    have h2 : j + (d + 1) = m := (Nat.succ_add j d).symm.trans h1
    have ih1 := pascal2 m (j + 1) d h1
    have ih2 := pascal2 m j (d + 1) h2
    show K.add (K.mul (pw K x (j + 2)) (gb K x (m + 1) (j + 2))) (gb K x (m + 1) (j + 1))
      = K.add (K.add (K.mul (pw K x (j + 2)) (gb K x m (j + 2))) (gb K x m (j + 1)))
          (K.mul (pw K x (d + 1)) (K.add (K.mul (pw K x (j + 1)) (gb K x m (j + 1))) (gb K x m j)))
    rw [ih1, ih2]
    show K.add (K.mul (K.mul (K.mul (pw K x j) x) x) (K.add (gb K x m (j + 2)) (K.mul (pw K x d) (gb K x m (j + 1)))))
        (K.add (gb K x m (j + 1)) (K.mul (K.mul (pw K x d) x) (gb K x m j)))
      = K.add (K.add (K.mul (K.mul (K.mul (pw K x j) x) x) (gb K x m (j + 2))) (gb K x m (j + 1)))
          (K.mul (K.mul (pw K x d) x) (K.add (K.mul (K.mul (pw K x j) x) (gb K x m (j + 1))) (gb K x m j)))
    lib_ring

/-- **Symmetry.** [a+b; a] = [a+b; b]. -/
theorem gb_symm : ∀ s a b, a + b = s → gb K x (a + b) a = gb K x (a + b) b
  | _, 0, b, _ => by rw [Nat.zero_add, gb_zero_col, gb_diag]
  | _, a + 1, 0, _ => by show gb K x (a + 1) (a + 1) = gb K x (a + 1) 0; rw [gb_zero_col, gb_diag]
  | 0, a + 1, b + 1, h => absurd h (fun e => Nat.noConfusion ((Nat.succ_add a (b + 1)).symm.trans e))
  | s + 1, a + 1, b + 1, h => by
    have hs : a + (b + 1) = s := Nat.succ.inj ((Nat.succ_add a (b + 1)).symm.trans h)
    have hs' : (a + 1) + b = s := (Nat.succ_add a b).trans hs
    have e : a + 1 + (b + 1) = (a + b + 1) + 1 := congrArg Nat.succ (Nat.succ_add a b)
    rw [e]
    -- left: first Pascal, right: second Pascal (j = b, d = a+1)
    show K.add (K.mul (pw K x (a + 1)) (gb K x (a + b + 1) (a + 1))) (gb K x (a + b + 1) a) = gb K x (a + b + 1 + 1) (b + 1)
    rw [pascal2 K x (a + b + 1) b (a + 1) ((Nat.add_comm b (a + 1)).trans (Nat.succ_add a b))]
    have sy1 : gb K x (a + b + 1) (a + 1) = gb K x (a + b + 1) b := by
      have := gb_symm s (a + 1) b hs'
      rwa [Nat.succ_add] at this
    have sy2 : gb K x (a + b + 1) a = gb K x (a + b + 1) (b + 1) := gb_symm s a (b + 1) hs
    rw [sy1, sy2]; lib_ring

end LibQBinomSym

#print axioms LibQBinomSym.gb_diag
#print axioms LibQBinomSym.pascal2
#print axioms LibQBinomSym.gb_symm

#print axioms LibQBinomSym.gb_one_col
