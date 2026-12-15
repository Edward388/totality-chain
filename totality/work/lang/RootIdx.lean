/-
  lang/RootIdx — the roots of a factor G chosen consistently along root sequences (LGL P2d-0, T4, K7c, MG9d-3c-3g,
  toward the roots of the layer polynomial in Tower.galois). Let s i N be the level-N term of the i-th root
  sequence in the layer ℤ[y]/(g), with s i (N+1) ≡ s i N modulo the level-N modulus P N + 2. The test for index i
  at level N is lang/RootFix.pT on s i N. A passing test at level N + 1 passes at level N (mono_idx: G(x + m t) ≡
  G(x) mod m, lang/ConjSeq.ev_cong, and P N + 2 divides P (N+1) + 2). With the dichotomy of lang/RootDichM at every
  level and the two count bounds, lang/RootSel.count_family gives: exactly a indices pass at every level, and they
  are the same at every level (pick_idx); the bounds come from lang/RootFix.bound_int on the list of level-N terms
  (filt_map, bound_idx, pick_idx_int).
    filt_map, mono_idx, pick_idx, bound_idx, pick_idx_int
  Lean 4 core plus lang/RootFix, lang/ConjSeq; proofs by hand (lib_ring), no axioms.
-/
import lang.RootFix
import lang.ConjSeq
import lib.RingTac

namespace RootIdx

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
open FiltCount (filt filt_t filt_f)
open DivTestK (dvK dvK_true dvK_of)
open RootFix (pT iota_nat_mul)

/-- counting through a map. -/
theorem filt_map {A B : Type} (p : B → Bool) (f : A → B) :
    ∀ l : List A, (filt (fun i => p (f i)) l).length = (filt p (l.map f)).length
  | [] => rfl
  | a :: l => by
    show (filt (fun i => p (f i)) (a :: l)).length = (filt p (f a :: l.map f)).length
    cases h : p (f a) with
    | true =>
      rw [filt_t (fun i => p (f i)) a l h, filt_t p (f a) (l.map f) h]
      exact congrArg Nat.succ (filt_map p f l)
    | false =>
      rw [filt_f (fun i => p (f i)) a l h, filt_f p (f a) (l.map f) h]
      exact filt_map p f l

/-- **a passing test at level N + 1 passes at level N.** -/
theorem mono_idx (P : Nat → Nat) (g : List Int) (G : List (QT intR intZT g)) (s : Nat → Nat → QT intR intZT g)
    (N i : Nat) (hP : Exists fun c : Nat => P (N + 1) + 1 + 1 = (P N + 1 + 1) * c)
    (hcomp : Exists fun t : QT intR intZT g => s i (N + 1)
      = (qRing intR intZT g).add (s i N) ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1))) t))
    (h : pT P g G (N + 1) (s i (N + 1)) = true) : pT P g G N (s i N) = true := by
  obtain ⟨a', ha'⟩ := dvK_true (P (N + 1)) g _ h
  obtain ⟨c, hc⟩ := hP
  obtain ⟨t, ht⟩ := hcomp
  obtain ⟨E, hE⟩ := ConjSeq.ev_cong (qRing intR intZT g) (s i N)
    ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1))) t G
  have e1 : ev (qRing intR intZT g) G (s i (N + 1)) = (qRing intR intZT g).add (ev (qRing intR intZT g) G (s i N))
      ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1))) E) := by
    rw [ht]
    exact hE
  have e3 : ev (qRing intR intZT g) G (s i N) = (qRing intR intZT g).add (ev (qRing intR intZT g) G (s i (N + 1)))
      ((qRing intR intZT g).neg ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1))) E)) := by
    rw [e1]
    lib_ring
  have e2 : ev (qRing intR intZT g) G (s i N) = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1)))
      ((qRing intR intZT g).add ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat c)) a')
        ((qRing intR intZT g).neg E)) := by
    rw [e3, ha', hc, iota_nat_mul g (P N + 1 + 1) c]
    lib_ring
  show dvK (P N) g (ev (qRing intR intZT g) G (s i N)) = true
  rw [e2]
  exact dvK_of (P N) g _

/-- **the same indices pass at every level, exactly a of them.** -/
theorem pick_idx (P Q : Nat → Nat) (g : List Int) (G B : List (QT intR intZT g)) (s : Nat → Nat → QT intR intZT g)
    (l : List Nat) (a b : Nat)
    (hdich : ∀ N i, i ∈ l →
      Or (Exists fun w : QT intR intZT g => ev (qRing intR intZT g) G (s i N)
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1))) w)
        (Exists fun w : QT intR intZT g => ev (qRing intR intZT g) B (s i N)
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (Q N + 1 + 1))) w))
    (hP : ∀ N, Exists fun c : Nat => P (N + 1) + 1 + 1 = (P N + 1 + 1) * c)
    (hcomp : ∀ N i, i ∈ l → Exists fun t : QT intR intZT g => s i (N + 1)
      = (qRing intR intZT g).add (s i N) ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1))) t))
    (hp : ∀ N, (filt (fun i => pT P g G N (s i N)) l).length ≤ a)
    (hq : ∀ N, (filt (fun i => pT Q g B N (s i N)) l).length ≤ b) (hab : a + b = l.length) :
    (∀ N, (filt (fun i => pT P g G N (s i N)) l).length = a) ∧
      ∀ N i, i ∈ l → pT P g G N (s i N) = pT P g G 0 (s i 0) :=
  RootSel.count_family (fun N i => pT P g G N (s i N)) (fun N i => pT Q g B N (s i N)) l a b
    (fun N i hi hf => match hdich N i hi with
      | Or.inl ⟨w, hw⟩ => False.elim (RootFix.pT_false P g G N (s i N) hf w hw)
      | Or.inr ⟨w, hw⟩ => by
        show dvK (Q N) g (ev (qRing intR intZT g) B (s i N)) = true
        rw [hw]
        exact dvK_of (Q N) g w)
    hp hq hab (fun N i hi h => mono_idx P g G s N i (hP N) (hcomp N i hi) h)

/-- **the count bound at level N, from the list of level-N terms.** -/
theorem bound_idx (g : List Int) (hg : 1 ≤ g.length) (Zq : ZTest (qRing intR intZT g)) (l' d : Nat)
    (P : Nat → Nat) (G : List (QT intR intZT g)) (i0 : Nat)
    (hi : coef (qRing intR intZT g) G i0 = (qRing intR intZT g).one)
    (hc : ∀ K, Exists fun c : Nat => P K + 1 + 1 = (l' + 2) ^ ((d + 1) ^ tri G.length) * c)
    (s : Nat → Nat → QT intR intZT g) (l : List Nat) (N : Nat)
    (hl : AllPair (qRing intR intZT g)
      ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ ((d + 1) ^ tri G.length))))
      ((iota intR intZT g).f (Int.ofNat (d + 1))) (l.map fun i => s i N)) (a : Nat) (ha : G.length = a + 1) :
    (filt (fun i => pT P g G N (s i N)) l).length ≤ a := by
  rw [filt_map (pT P g G N) (fun i => s i N) l]
  exact RootFix.bound_int g hg Zq l' d P G i0 hi hc (l.map fun i => s i N) hl a ha N

/-- **the roots of G chosen consistently along the root sequences, with the bounds from the layer.** -/
theorem pick_idx_int (g : List Int) (hg : 1 ≤ g.length) (Zq : ZTest (qRing intR intZT g)) (l' d : Nat)
    (P Q : Nat → Nat) (G B : List (QT intR intZT g)) (s : Nat → Nat → QT intR intZT g) (l : List Nat)
    (a b i0 j0 : Nat)
    (hi : coef (qRing intR intZT g) G i0 = (qRing intR intZT g).one)
    (hj : coef (qRing intR intZT g) B j0 = (qRing intR intZT g).one)
    (ha : G.length = a + 1) (hb : B.length = b + 1) (hab : a + b = l.length)
    (hdich : ∀ N i, i ∈ l →
      Or (Exists fun w : QT intR intZT g => ev (qRing intR intZT g) G (s i N)
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1))) w)
        (Exists fun w : QT intR intZT g => ev (qRing intR intZT g) B (s i N)
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (Q N + 1 + 1))) w))
    (hP : ∀ N, Exists fun c : Nat => P (N + 1) + 1 + 1 = (P N + 1 + 1) * c)
    (hcomp : ∀ N i, i ∈ l → Exists fun t : QT intR intZT g => s i (N + 1)
      = (qRing intR intZT g).add (s i N) ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1))) t))
    (hcP : ∀ K, Exists fun c : Nat => P K + 1 + 1 = (l' + 2) ^ ((d + 1) ^ tri G.length) * c)
    (hcQ : ∀ K, Exists fun c : Nat => Q K + 1 + 1 = (l' + 2) ^ ((d + 1) ^ tri B.length) * c)
    (hlG : ∀ N, AllPair (qRing intR intZT g)
      ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ ((d + 1) ^ tri G.length))))
      ((iota intR intZT g).f (Int.ofNat (d + 1))) (l.map fun i => s i N))
    (hlB : ∀ N, AllPair (qRing intR intZT g)
      ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ ((d + 1) ^ tri B.length))))
      ((iota intR intZT g).f (Int.ofNat (d + 1))) (l.map fun i => s i N)) :
    (∀ N, (filt (fun i => pT P g G N (s i N)) l).length = a) ∧
      ∀ N i, i ∈ l → pT P g G N (s i N) = pT P g G 0 (s i 0) :=
  pick_idx P Q g G B s l a b hdich hP hcomp
    (fun N => bound_idx g hg Zq l' d P G i0 hi hcP s l N (hlG N) a ha)
    (fun N => bound_idx g hg Zq l' d Q B j0 hj hcQ s l N (hlB N) b hb) hab

end RootIdx

#print axioms RootIdx.filt_map
#print axioms RootIdx.mono_idx
#print axioms RootIdx.pick_idx
#print axioms RootIdx.bound_idx
#print axioms RootIdx.pick_idx_int
