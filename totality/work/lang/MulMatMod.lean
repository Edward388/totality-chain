/-
  lang/MulMatMod — congruent elements of an integer layer have congruent characteristic polynomials (LGL P2d-0,
  K7c, MG9d-3c-3h: the bridge from a global θ approximating a local generator β modulo ℓ² to the coefficients of
  the local factors). Q = ℤ[y]/(G), G = h ++ [1] monic (lang/PolQuotZ), with coordinates coord_s (lang/MulMat).
  The integer multiplication matrix of g has the entries coord_i (g θ^j) (mulMatZ, built by the recursive tables
  lst, mtx). Then
      coord_i ((a + ι(M) c) θ^j) = coord_i (a θ^j) + M · coord_i (c θ^j)                          (tcol_shift)
  so the multiplication matrices of a + ι(M) c and a agree entrywise modulo M (mm_mod) and, by
  lang/CharPolyMod.charPoly_mod, so do their characteristic polynomials (cp_mod). Coordinatewise congruences
  coord_s b = coord_s a + M k_s give b = a + ι(M) Σ k_s θ^s (ssum_ext, ssum_lin, coord_cong; lang/MulMat.expand),
  hence the same conclusion (cp_coord).
    lst, mtx, len_mtx, lst_mod, mtx_mod, mat_mod, mulMatZ, tcol_shift, mm_mod, cp_mod, ssum_ext, ssum_lin,
    coord_cong, cp_coord
  Lean 4 core plus lang/MulMat, lang/CharPolyMod, lib/IntRing (lib_int); proofs by hand (lib_ring), no axioms.
-/
import lang.MulMat
import lang.CharPolyMod
import lang.LocDich
import lib.IntRing
import lib.RingTac

namespace MulMatMod

open DetChain LibRing
open LibInt (intR)
open LocDich (intZT)
open PolQuotZ (QT qRing)
open AdjRootZ (iota theta)
open NumField (cf PEqMod)
open GalRep (Mat entry MatEqMod charPoly)

/-- the list f 0, …, f (t − 1). -/
def lst (f : Nat → Int) : Nat → List Int
  | 0 => []
  | t + 1 => f 0 :: lst (fun j => f (j + 1)) t

/-- the t × n table with rows F i. -/
def mtx (F : Nat → Nat → Int) (n : Nat) : Nat → Mat
  | 0 => []
  | t + 1 => lst (F 0) n :: mtx (fun i => F (i + 1)) n t

theorem len_mtx : ∀ (F : Nat → Nat → Int) (n t : Nat), (mtx F n t).length = t
  | _, _, 0 => rfl
  | F, n, t + 1 => congrArg (· + 1) (len_mtx (fun i => F (i + 1)) n t)

theorem lst_mod (m : Int) : ∀ (t : Nat) (f g : Nat → Int), (∀ j, Exists fun k : Int => f j - g j = m * k) →
    ∀ j, Exists fun k : Int => cf (lst f t) j - cf (lst g t) j = m * k
  | 0, _, _, _, _ => ⟨0, by
      show (0 : Int) - 0 = m * 0
      lib_int⟩
  | _ + 1, _, _, h, 0 => h 0
  | t + 1, f, g, h, j + 1 => lst_mod m t (fun j => f (j + 1)) (fun j => g (j + 1)) (fun j => h (j + 1)) j

theorem mtx_mod (m : Int) : ∀ (t : Nat) (F G : Nat → Nat → Int) (n : Nat),
    (∀ i j, Exists fun k : Int => F i j - G i j = m * k) →
    ∀ i j, Exists fun k : Int => entry (mtx F n t) i j - entry (mtx G n t) i j = m * k
  | 0, _, _, _, _, _, _ => ⟨0, by
      show (0 : Int) - 0 = m * 0
      lib_int⟩
  | _ + 1, F, G, n, h, 0, j => lst_mod m n (F 0) (G 0) (h 0) j
  | t + 1, F, G, n, h, i + 1, j =>
      mtx_mod m t (fun i => F (i + 1)) (fun i => G (i + 1)) n (fun i => h (i + 1)) i j

/-- **entrywise congruent tables give congruent matrices.** -/
theorem mat_mod (m : Int) (t n : Nat) (F G : Nat → Nat → Int)
    (h : ∀ i j, Exists fun k : Int => F i j - G i j = m * k) : MatEqMod m (mtx F n t) (mtx G n t) :=
  ⟨(len_mtx F n t).trans (len_mtx G n t).symm, mtx_mod m t F G n h⟩

section
variable (h : List Int)

/-- **the integer multiplication matrix of g**: entry (i, j) = coord_i (g θ^j). -/
def mulMatZ (g : QT intR intZT h) : Mat :=
  mtx (fun i j => MulMat.Tcol intR intZT h g i j) h.length h.length

/-- **coordinates of (a + ι(M) c) θ^j.** -/
theorem tcol_shift (M : Int) (a c : QT intR intZT h) (i j : Nat) :
    MulMat.Tcol intR intZT h ((qRing intR intZT h).add a ((qRing intR intZT h).mul ((iota intR intZT h).f M) c)) i j
      = MulMat.Tcol intR intZT h a i j + M * MulMat.Tcol intR intZT h c i j := by
  have e : (qRing intR intZT h).mul
        ((qRing intR intZT h).add a ((qRing intR intZT h).mul ((iota intR intZT h).f M) c)) (MulMat.pwQ intR intZT h j)
      = (qRing intR intZT h).add ((qRing intR intZT h).mul a (MulMat.pwQ intR intZT h j))
        ((qRing intR intZT h).mul ((iota intR intZT h).f M)
          ((qRing intR intZT h).mul c (MulMat.pwQ intR intZT h j))) := by
    lib_ring
  show MulMat.coord intR intZT h i ((qRing intR intZT h).mul
      ((qRing intR intZT h).add a ((qRing intR intZT h).mul ((iota intR intZT h).f M) c)) (MulMat.pwQ intR intZT h j)) = _
  rw [e, MulMat.coord_add, MulMat.coord_scal]
  rfl

/-- **congruent elements have congruent multiplication matrices.** -/
theorem mm_mod (M : Int) (a c : QT intR intZT h) :
    MatEqMod M (mulMatZ h ((qRing intR intZT h).add a ((qRing intR intZT h).mul ((iota intR intZT h).f M) c)))
      (mulMatZ h a) :=
  mat_mod M h.length h.length _ _ (fun i j => ⟨MulMat.Tcol intR intZT h c i j, by
    show MulMat.Tcol intR intZT h ((qRing intR intZT h).add a ((qRing intR intZT h).mul ((iota intR intZT h).f M) c)) i j
      - MulMat.Tcol intR intZT h a i j = M * MulMat.Tcol intR intZT h c i j
    rw [tcol_shift]
    lib_int⟩)

/-- **and congruent characteristic polynomials.** -/
theorem cp_mod (M : Int) (a c : QT intR intZT h) :
    PEqMod M (charPoly h.length
        (mulMatZ h ((qRing intR intZT h).add a ((qRing intR intZT h).mul ((iota intR intZT h).f M) c))))
      (charPoly h.length (mulMatZ h a)) :=
  CharPolyMod.charPoly_mod M h.length _ _ (mm_mod h M a c)

theorem ssum_ext : ∀ (t : Nat) (f g : Nat → Int), (∀ s, f s = g s) →
    MulMat.Ssum intR intZT h t f = MulMat.Ssum intR intZT h t g
  | 0, _, _, _ => rfl
  | t + 1, f, g, e => by
    show (qRing intR intZT h).add ((iota intR intZT h).f (f 0))
        ((qRing intR intZT h).mul (theta intR intZT h) (MulMat.Ssum intR intZT h t (fun s => f (s + 1))))
      = (qRing intR intZT h).add ((iota intR intZT h).f (g 0))
        ((qRing intR intZT h).mul (theta intR intZT h) (MulMat.Ssum intR intZT h t (fun s => g (s + 1))))
    rw [e 0, ssum_ext t (fun s => f (s + 1)) (fun s => g (s + 1)) (fun s => e (s + 1))]

/-- **Σ (f_s + M k_s) θ^s = Σ f_s θ^s + ι(M) Σ k_s θ^s.** -/
theorem ssum_lin (M : Int) : ∀ (t : Nat) (f k : Nat → Int),
    MulMat.Ssum intR intZT h t (fun s => f s + M * k s)
      = (qRing intR intZT h).add (MulMat.Ssum intR intZT h t f)
        ((qRing intR intZT h).mul ((iota intR intZT h).f M) (MulMat.Ssum intR intZT h t k))
  | 0, _, _ => by
    show (qRing intR intZT h).zero
      = (qRing intR intZT h).add (qRing intR intZT h).zero
        ((qRing intR intZT h).mul ((iota intR intZT h).f M) (qRing intR intZT h).zero)
    lib_ring
  | t + 1, f, k => by
    have ih : MulMat.Ssum intR intZT h t (fun s => f (s + 1) + M * k (s + 1))
        = (qRing intR intZT h).add (MulMat.Ssum intR intZT h t (fun s => f (s + 1)))
          ((qRing intR intZT h).mul ((iota intR intZT h).f M) (MulMat.Ssum intR intZT h t (fun s => k (s + 1)))) :=
      ssum_lin M t (fun s => f (s + 1)) (fun s => k (s + 1))
    show (qRing intR intZT h).add ((iota intR intZT h).f (intR.add (f 0) (intR.mul M (k 0))))
        ((qRing intR intZT h).mul (theta intR intZT h) (MulMat.Ssum intR intZT h t (fun s => f (s + 1) + M * k (s + 1))))
      = (qRing intR intZT h).add
        ((qRing intR intZT h).add ((iota intR intZT h).f (f 0))
          ((qRing intR intZT h).mul (theta intR intZT h) (MulMat.Ssum intR intZT h t (fun s => f (s + 1)))))
        ((qRing intR intZT h).mul ((iota intR intZT h).f M)
          ((qRing intR intZT h).add ((iota intR intZT h).f (k 0))
            ((qRing intR intZT h).mul (theta intR intZT h) (MulMat.Ssum intR intZT h t (fun s => k (s + 1))))))
    rw [ih, (iota intR intZT h).add, (iota intR intZT h).mul]
    lib_ring

/-- **coordinatewise congruent elements**: coord_s b = coord_s a + M k_s ⇒ b = a + ι(M) Σ k_s θ^s. -/
theorem coord_cong (M : Int) (a b : QT intR intZT h) (k : Nat → Int)
    (hk : ∀ s, MulMat.coord intR intZT h s b = MulMat.coord intR intZT h s a + M * k s) :
    b = (qRing intR intZT h).add a
      ((qRing intR intZT h).mul ((iota intR intZT h).f M) (MulMat.Ssum intR intZT h h.length k)) :=
  (MulMat.expand intR intZT h b).symm.trans
    ((ssum_ext h h.length _ (fun s => MulMat.coord intR intZT h s a + M * k s) hk).trans
      ((ssum_lin h M h.length (fun s => MulMat.coord intR intZT h s a) k).trans
        (congrArg (fun z => (qRing intR intZT h).add z
          ((qRing intR intZT h).mul ((iota intR intZT h).f M) (MulMat.Ssum intR intZT h h.length k)))
          (MulMat.expand intR intZT h a))))

/-- **coordinatewise congruent elements have congruent characteristic polynomials.** -/
theorem cp_coord (M : Int) (a b : QT intR intZT h) (k : Nat → Int)
    (hk : ∀ s, MulMat.coord intR intZT h s b = MulMat.coord intR intZT h s a + M * k s) :
    PEqMod M (charPoly h.length (mulMatZ h b)) (charPoly h.length (mulMatZ h a)) := by
  rw [coord_cong h M a b k hk]
  exact cp_mod h M a (MulMat.Ssum intR intZT h h.length k)

end

end MulMatMod

#print axioms MulMatMod.lst
#print axioms MulMatMod.mtx
#print axioms MulMatMod.len_mtx
#print axioms MulMatMod.lst_mod
#print axioms MulMatMod.mtx_mod
#print axioms MulMatMod.mat_mod
#print axioms MulMatMod.mulMatZ
#print axioms MulMatMod.tcol_shift
#print axioms MulMatMod.mm_mod
#print axioms MulMatMod.cp_mod
#print axioms MulMatMod.ssum_ext
#print axioms MulMatMod.ssum_lin
#print axioms MulMatMod.coord_cong
#print axioms MulMatMod.cp_coord
