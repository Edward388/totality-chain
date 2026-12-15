/-
  lang/RootFix — the roots of a factor G of H = G b fixed among the approximate roots of H, by decidable tests
  (LGL P2d-0, T4, K7c, MG9d-3c-3e, toward the roots of the layer polynomial in Tower.galois). In the layer
  ℤ[y]/(g) the test at precision K is
      pT P g G K s = dvK (P K) g (G(s))          (is G(s) a multiple of P K + 2? lang/DivTestK)
  A passing test at a precision divisible by the next one passes there (mult_down, pT_mono); a passing test at a
  precision divisible by M gives an approximate root up to M (pT_root). If at every precision K each entry s of l
  has G(s) ≡ 0 mod P K + 2 or b(s) ≡ 0 mod Q K + 2 (lang/RootDich), and at most a, b entries pass the two tests
  with a + b = |l|, then exactly a entries pass the test for G at every precision and the passing entries do not
  depend on the precision (pick, from lang/RootSel.count_family). With the bound lang/RootCntL.count_int for both
  tests (pick_int) the hypotheses on the counts become: G, b with a coefficient 1, |G| = a + 1, |b| = b + 1, and l
  pairwise distinct up to d + 1 at the two precisions of lang/HSplitE.
    pT, iota_nat_mul, mult_down, pT_mono, pT_root, pT_false, pick, bound_int, pick_int
  Lean 4 core plus lang/DivTestK, lang/RootSel, lang/RootCntL; proofs by hand, no axioms.
-/
import lang.DivTestK
import lang.RootSel
import lang.RootCntL

namespace RootFix

open DetChain LibRing
open LibInt (intR)
open LibPoly (ev)
open Found.Mot57 (coef)
open Found.Mot60 (ZTest)
open PolQuotZ (QT qRing)
open AdjRootZ (iota)
open LocDich (intZT)
open HSplitC (AllPair)
open HSplitD (tri)
open FiltCount (filt)
open DivTestK (dvK dvK_true dvK_of dvK_false)

/-- the test at precision K: is G(s) a multiple of P K + 2? -/
def pT (P : Nat → Nat) (g : List Int) (G : List (QT intR intZT g)) (K : Nat) (s : QT intR intZT g) : Bool :=
  dvK (P K) g (ev (qRing intR intZT g) G s)

theorem iota_nat_mul (g : List Int) (x c : Nat) :
    (iota intR intZT g).f (Int.ofNat (x * c))
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat x)) ((iota intR intZT g).f (Int.ofNat c)) :=
  (iota intR intZT g).mul (Int.ofNat x) (Int.ofNat c)

/-- **a multiple of m + 2 is a multiple of every divisor m′ + 2.** -/
theorem mult_down (g : List Int) (m m' c : Nat) (hm : m + 1 + 1 = (m' + 1 + 1) * c) (z : QT intR intZT g)
    (h : dvK m g z = true) : dvK m' g z = true := by
  obtain ⟨a, ha⟩ := dvK_true m g z h
  rw [ha, hm, iota_nat_mul g (m' + 1 + 1) c, (qRing intR intZT g).mul_assoc]
  exact dvK_of m' g _

theorem pT_mono (P : Nat → Nat) (g : List Int) (G : List (QT intR intZT g)) (l : List (QT intR intZT g))
    (hP : ∀ K, Exists fun c : Nat => P (K + 1) + 1 + 1 = (P K + 1 + 1) * c) :
    ∀ K x, x ∈ l → pT P g G (K + 1) x = true → pT P g G K x = true := fun K _ _ h => by
  obtain ⟨c, hc⟩ := hP K
  exact mult_down g (P (K + 1)) (P K) c hc _ h

/-- **a passing test at a precision divisible by M gives an approximate root up to M.** -/
theorem pT_root (P : Nat → Nat) (g : List Int) (G : List (QT intR intZT g)) (M K c : Nat)
    (hc : P K + 1 + 1 = M * c) (s : QT intR intZT g) (h : pT P g G K s = true) :
    Exists fun e : QT intR intZT g =>
      ev (qRing intR intZT g) G s = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat M)) e := by
  obtain ⟨a, ha⟩ := dvK_true (P K) g _ h
  refine ⟨(qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat c)) a, ?_⟩
  rw [ha, hc, iota_nat_mul g M c, (qRing intR intZT g).mul_assoc]

theorem pT_false (P : Nat → Nat) (g : List Int) (G : List (QT intR intZT g)) (K : Nat) (s : QT intR intZT g)
    (h : pT P g G K s = false) (a : QT intR intZT g)
    (ha : ev (qRing intR intZT g) G s = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P K + 1 + 1))) a) :
    False :=
  dvK_false (P K) g _ h a ha

/-- **the roots of G among the approximate roots of H = G b, fixed at every precision.** -/
theorem pick (P Q : Nat → Nat) (g : List Int) (G B l : List (QT intR intZT g)) (a b : Nat)
    (hdich : ∀ K s, s ∈ l →
      Or (Exists fun w : QT intR intZT g => ev (qRing intR intZT g) G s
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P K + 1 + 1))) w)
        (Exists fun w : QT intR intZT g => ev (qRing intR intZT g) B s
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (Q K + 1 + 1))) w))
    (hP : ∀ K, Exists fun c : Nat => P (K + 1) + 1 + 1 = (P K + 1 + 1) * c)
    (hp : ∀ K, (filt (pT P g G K) l).length ≤ a) (hq : ∀ K, (filt (pT Q g B K) l).length ≤ b)
    (hab : a + b = l.length) :
    (∀ K, (filt (pT P g G K) l).length = a) ∧ ∀ K x, x ∈ l → pT P g G K x = pT P g G 0 x :=
  RootSel.count_family (pT P g G) (pT Q g B) l a b
    (fun K x hx hf => match hdich K x hx with
      | Or.inl ⟨w, hw⟩ => False.elim (pT_false P g G K x hf w hw)
      | Or.inr ⟨w, hw⟩ => by
        show dvK (Q K) g (ev (qRing intR intZT g) B x) = true
        rw [hw]
        exact dvK_of (Q K) g w)
    hp hq hab (pT_mono P g G l hP)

/-- **the count bound for the test, in an integer layer.** -/
theorem bound_int (g : List Int) (hg : 1 ≤ g.length) (Zq : ZTest (qRing intR intZT g)) (l' d : Nat)
    (P : Nat → Nat) (G : List (QT intR intZT g)) (i : Nat) (hi : coef (qRing intR intZT g) G i = (qRing intR intZT g).one)
    (hc : ∀ K, Exists fun c : Nat => P K + 1 + 1 = (l' + 2) ^ ((d + 1) ^ tri G.length) * c)
    (l : List (QT intR intZT g))
    (hl : AllPair (qRing intR intZT g)
      ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ ((d + 1) ^ tri G.length))))
      ((iota intR intZT g).f (Int.ofNat (d + 1))) l) (a : Nat) (ha : G.length = a + 1) (K : Nat) :
    (filt (pT P g G K) l).length ≤ a := by
  have h := RootCntL.count_int g hg Zq l' d G i hi (pT P g G K) (fun s hs => by
    obtain ⟨c, hcK⟩ := hc K
    exact pT_root P g G _ K c hcK s hs) l hl
  rw [ha] at h
  exact Nat.le_of_succ_le_succ h

/-- **the roots of G fixed, with the count bounds from the layer.** -/
theorem pick_int (g : List Int) (hg : 1 ≤ g.length) (Zq : ZTest (qRing intR intZT g)) (l' d : Nat)
    (P Q : Nat → Nat) (G B l : List (QT intR intZT g)) (a b i j : Nat)
    (hi : coef (qRing intR intZT g) G i = (qRing intR intZT g).one)
    (hj : coef (qRing intR intZT g) B j = (qRing intR intZT g).one)
    (ha : G.length = a + 1) (hb : B.length = b + 1) (hab : a + b = l.length)
    (hdich : ∀ K s, s ∈ l →
      Or (Exists fun w : QT intR intZT g => ev (qRing intR intZT g) G s
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P K + 1 + 1))) w)
        (Exists fun w : QT intR intZT g => ev (qRing intR intZT g) B s
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (Q K + 1 + 1))) w))
    (hP : ∀ K, Exists fun c : Nat => P (K + 1) + 1 + 1 = (P K + 1 + 1) * c)
    (hcP : ∀ K, Exists fun c : Nat => P K + 1 + 1 = (l' + 2) ^ ((d + 1) ^ tri G.length) * c)
    (hcQ : ∀ K, Exists fun c : Nat => Q K + 1 + 1 = (l' + 2) ^ ((d + 1) ^ tri B.length) * c)
    (hlG : AllPair (qRing intR intZT g)
      ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ ((d + 1) ^ tri G.length))))
      ((iota intR intZT g).f (Int.ofNat (d + 1))) l)
    (hlB : AllPair (qRing intR intZT g)
      ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ ((d + 1) ^ tri B.length))))
      ((iota intR intZT g).f (Int.ofNat (d + 1))) l) :
    (∀ K, (filt (pT P g G K) l).length = a) ∧ ∀ K x, x ∈ l → pT P g G K x = pT P g G 0 x :=
  pick P Q g G B l a b hdich hP (bound_int g hg Zq l' d P G i hi hcP l hlG a ha)
    (bound_int g hg Zq l' d Q B j hj hcQ l hlB b hb) hab

end RootFix

#print axioms RootFix.pT
#print axioms RootFix.iota_nat_mul
#print axioms RootFix.mult_down
#print axioms RootFix.pT_mono
#print axioms RootFix.pT_root
#print axioms RootFix.pT_false
#print axioms RootFix.pick
#print axioms RootFix.bound_int
#print axioms RootFix.pick_int
