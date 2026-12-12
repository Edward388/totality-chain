/-
  ym/CellPoly — T45, G78m 6f-A′-2g: interval certificates for a difference of two double sums of monomials,
      Z x = Σ_{c<C1} Σ_{t<T} a(c,t)·x^{e(c,t)} − Σ_{c<C2} Σ_{t<T} b(c,t)·x^{f(c,t)}      (a, b, e, f : Nat → Nat → Nat).
  On a cell l ≤ D·x ≤ h the Nat check
      Σ b·h^f·D^{E−f} ≤ Σ a·l^e·D^{E−e}     (all exponents ≤ E)
  gives D^E·Z x ≥ 0, hence Z x ≥ 0.
    nsum, allB, lowN, upN, expOK, cellOK, chainOK   (Nat side, decided by the kernel)
    allB_sound, term_lo, term_hi, sum1_lo, sum1_hi, low_le, up_le, cell_nn
    chain_nn    a certified chain of cells l₀ < l₁ < … covers l₀ ≤ D·x ≤ l_last
  Lean 4 core only, no axioms.
-/
import ym.PairCells
import ym.MonoExpr
import ym.AltSum
import ym.N0CellD

namespace CellPoly

open YMChain LinkIntegral SU2Char

def nsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => nsum f n + f n

def allB (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allB p n && p n

def lowN (l D E : Nat) (a e : Nat → Nat → Nat) (C T : Nat) : Nat :=
  nsum (fun c => nsum (fun t => a c t * l ^ e c t * D ^ (E - e c t)) T) C

def upN (h D E : Nat) (b f : Nat → Nat → Nat) (C T : Nat) : Nat :=
  nsum (fun c => nsum (fun t => b c t * h ^ f c t * D ^ (E - f c t)) T) C

def expOK (e : Nat → Nat → Nat) (E C T : Nat) : Bool :=
  allB (fun c => allB (fun t => Nat.ble (e c t) E) T) C

def cellOK (D E : Nat) (a e b f : Nat → Nat → Nat) (C1 C2 T : Nat) (l h : Nat) : Bool :=
  Nat.ble (upN h D E b f C2 T) (lowN l D E a e C1 T) && (expOK e E C1 T && expOK f E C2 T)

def chainOK (D E : Nat) (a e b f : Nat → Nat → Nat) (C1 C2 T : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | l, l' :: ls => cellOK D E a e b f C1 C2 T l l' && chainOK D E a e b f C1 C2 T l' ls

theorem allB_sound (p : Nat → Bool) (i : Nat) : ∀ n, allB p (i + 1 + n) = true → p i = true
  | 0, h => PairCells.band_r _ _ h
  | n + 1, h => allB_sound p i n (PairCells.band_l _ _ h)

theorem allB_lt (p : Nat → Bool) (n i : Nat) (h : allB p n = true) (hi : i < n) : p i = true := by
  obtain ⟨k, hk⟩ := Nat.le.dest hi
  rw [← hk] at h
  exact allB_sound p i k h

theorem expOK_le (e : Nat → Nat → Nat) (E C T c t : Nat) (h : expOK e E C T = true) (hc : c < C) (ht : t < T) :
    e c t ≤ E :=
  Nat.le_of_ble_eq_true (allB_lt _ T t (allB_lt _ C c h hc) ht)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def S2 (x : R) (a e : Nat → Nat → Nat) (C T : Nat) : R :=
  QBinom.sumN K (fun c => QBinom.sumN K (fun t => K.mul (cN K (a c t)) (pwR K x (e c t))) T) C

def Z (x : R) (a e b f : Nat → Nat → Nat) (C1 C2 T : Nat) : R :=
  K.add (S2 K x a e C1 T) (K.neg (S2 K x b f C2 T))

theorem term_lo (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (D l E a e : Nat) (he : e ≤ E)
    (hl : O.le (cN K l) (K.mul (cN K D) x)) :
    O.le (cN K (a * l ^ e * D ^ (E - e))) (K.mul (cN K (D ^ E)) (K.mul (cN K a) (pwR K x e))) := by
  have p1 := PairCert.pw_lo K O h1 x l D hx0 hl e
  have k := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 a) (SU2CharExp.cN_nn K O h1 (D ^ (E - e)))
  have m := O.mul_le_mul_right _ _ _ p1 k
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m (N0Close.le_eq K O _ _ ?_))
  · rw [SU2CharExp.cN_mul K, SU2CharExp.cN_mul K]
    generalize cN K a = A; generalize cN K (l ^ e) = L; generalize cN K (D ^ (E - e)) = M; lib_ring
  · rw [PairCert.cN_pow K D E, PairCert.cN_pow K D e, PairCert.cN_pow K D (E - e), MonoExpr.pw_split K (cN K D) e E he]
    generalize pwR K (cN K D) e = U; generalize pwR K (cN K D) (E - e) = V; generalize cN K a = A
    generalize pwR K x e = X; lib_ring

theorem term_hi (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (D h E b f : Nat) (hf : f ≤ E)
    (hu : O.le (K.mul (cN K D) x) (cN K h)) :
    O.le (K.mul (cN K (D ^ E)) (K.mul (cN K b) (pwR K x f))) (cN K (b * h ^ f * D ^ (E - f))) := by
  have p1 := PairCert.pw_hi K O h1 x h D hx0 hu f
  have k := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 b) (SU2CharExp.cN_nn K O h1 (D ^ (E - f)))
  have m := O.mul_le_mul_right _ _ _ p1 k
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m (N0Close.le_eq K O _ _ ?_))
  · rw [PairCert.cN_pow K D E, PairCert.cN_pow K D f, PairCert.cN_pow K D (E - f), MonoExpr.pw_split K (cN K D) f E hf]
    generalize pwR K (cN K D) f = U; generalize pwR K (cN K D) (E - f) = V; generalize cN K b = B
    generalize pwR K x f = X; lib_ring
  · rw [SU2CharExp.cN_mul K, SU2CharExp.cN_mul K]
    generalize cN K b = B; generalize cN K (h ^ f) = L; generalize cN K (D ^ (E - f)) = M; lib_ring

theorem sum1_lo (W : R) (g : Nat → R) (F : Nat → Nat) :
    ∀ n, (∀ i, i < n → O.le (cN K (F i)) (K.mul W (g i))) → O.le (cN K (nsum F n)) (K.mul W (QBinom.sumN K g n))
  | 0, _ => N0Close.le_eq K O _ _ (by show K.zero = K.mul W K.zero; lib_ring)
  | n + 1, h => by
    have ih := sum1_lo W g F n (fun i hi => h i (Nat.le.step hi))
    have s := O.add_le_add _ _ _ _ ih (h n (Nat.le_refl _))
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
    · exact SU2Char.cN_add K _ _
    · show K.add (K.mul W (QBinom.sumN K g n)) (K.mul W (g n)) = K.mul W (K.add (QBinom.sumN K g n) (g n))
      generalize QBinom.sumN K g n = u; generalize g n = v; lib_ring

theorem sum1_hi (W : R) (g : Nat → R) (F : Nat → Nat) :
    ∀ n, (∀ i, i < n → O.le (K.mul W (g i)) (cN K (F i))) → O.le (K.mul W (QBinom.sumN K g n)) (cN K (nsum F n))
  | 0, _ => N0Close.le_eq K O _ _ (by show K.mul W K.zero = K.zero; lib_ring)
  | n + 1, h => by
    have ih := sum1_hi W g F n (fun i hi => h i (Nat.le.step hi))
    have s := O.add_le_add _ _ _ _ ih (h n (Nat.le_refl _))
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
    · show K.mul W (K.add (QBinom.sumN K g n) (g n)) = K.add (K.mul W (QBinom.sumN K g n)) (K.mul W (g n))
      generalize QBinom.sumN K g n = u; generalize g n = v; lib_ring
    · exact (SU2Char.cN_add K _ _).symm

theorem low_le (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (D l E : Nat) (a e : Nat → Nat → Nat)
    (C T : Nat) (hE : expOK e E C T = true) (hl : O.le (cN K l) (K.mul (cN K D) x)) :
    O.le (cN K (lowN l D E a e C T)) (K.mul (cN K (D ^ E)) (S2 K x a e C T)) :=
  sum1_lo K O _ _ _ C (fun c hc => sum1_lo K O _ _ _ T (fun t ht =>
    term_lo K O h1 x hx0 D l E (a c t) (e c t) (expOK_le e E C T c t hE hc ht) hl))

theorem up_le (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (D h E : Nat) (b f : Nat → Nat → Nat)
    (C T : Nat) (hE : expOK f E C T = true) (hu : O.le (K.mul (cN K D) x) (cN K h)) :
    O.le (K.mul (cN K (D ^ E)) (S2 K x b f C T)) (cN K (upN h D E b f C T)) :=
  sum1_hi K O _ _ _ C (fun c hc => sum1_hi K O _ _ _ T (fun t ht =>
    term_hi K O h1 x hx0 D h E (b c t) (f c t) (expOK_le f E C T c t hE hc ht) hu))

theorem cell_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (D E : Nat) (a e b f : Nat → Nat → Nat) (C1 C2 T l h : Nat) (hD : 1 ≤ D)
    (hc : cellOK D E a e b f C1 C2 T l h = true)
    (hl : O.le (cN K l) (K.mul (cN K D) x)) (hu : O.le (K.mul (cN K D) x) (cN K h)) :
    O.le K.zero (Z K x a e b f C1 C2 T) := by
  have hc1 := PairCells.band_l _ _ hc
  have hc2 := PairCells.band_r _ _ hc
  have lo := low_le K O h1 x hx0 D l E a e C1 T (PairCells.band_l _ _ hc2) hl
  have up := up_le K O h1 x hx0 D h E b f C2 T (PairCells.band_r _ _ hc2) hu
  have mid := PairCert.cN_le_of_ble K O h1 _ _ hc1
  have w := O.le_trans _ _ _ up (O.le_trans _ _ _ mid lo)
  have g := AltSum.le_sub K O _ _ w
  have W1 : O.le K.one (cN K (D ^ E)) := by
    rw [PairCert.cN_pow K D E]
    exact PairCert.pw_ge_one K O h1 _ (N0CellD.one_le_cN K O h1 D hD) E
  apply O.pos_cancel _ _ (cN K (D ^ E)) (O.le_trans _ _ _ h1 W1) (N0CellD.ne_of_one_le K O h1 h10 _ W1)
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ g (N0Close.le_eq K O _ _ ?_))
  · generalize cN K (D ^ E) = W; lib_ring
  · unfold Z
    generalize cN K (D ^ E) = W; generalize S2 K x a e C1 T = u; generalize S2 K x b f C2 T = v; lib_ring

/-- **chain cover**: a certified chain of cells covers l₀ ≤ D·x ≤ l_last -/
theorem chain_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (D E : Nat) (a e b f : Nat → Nat → Nat) (C1 C2 T : Nat) (hD : 1 ≤ D) :
    ∀ (ls : List Nat) (l l' : Nat), chainOK D E a e b f C1 C2 T l (l' :: ls) = true →
    O.le (cN K l) (K.mul (cN K D) x) → O.le (K.mul (cN K D) x) (cN K (PairCells.lastP l' ls)) →
    O.le K.zero (Z K x a e b f C1 C2 T)
  | [], l, l', hc, hl, hu => cell_nn K O h1 h10 x hx0 D E a e b f C1 C2 T l l' hD (PairCells.band_l _ _ hc) hl hu
  | l'' :: ls, l, l', hc, hl, hu => by
    cases O.le_total (K.mul (cN K D) x) (cN K l') with
    | inl h => exact cell_nn K O h1 h10 x hx0 D E a e b f C1 C2 T l l' hD (PairCells.band_l _ _ hc) hl h
    | inr h => exact chain_nn h1 h10 x hx0 D E a e b f C1 C2 T hD ls l' l'' (PairCells.band_r _ _ hc) h hu

end CellPoly

#print axioms CellPoly.allB_sound
#print axioms CellPoly.allB_lt
#print axioms CellPoly.expOK_le
#print axioms CellPoly.term_lo
#print axioms CellPoly.term_hi
#print axioms CellPoly.sum1_lo
#print axioms CellPoly.sum1_hi
#print axioms CellPoly.low_le
#print axioms CellPoly.up_le
#print axioms CellPoly.cell_nn
#print axioms CellPoly.chain_nn
