/-
  lang/NormAbs — Trager norms for an abstract coordinate system (LGL P2d-0, T4). A coordinate system of rank m
  for a ring A over a ring S is a ring map ι : S → A, an element θ ∈ A and coordinates coord_i : A → S that are
  additive and S-linear with
      z = Σ_(s<m) ι(coord_s z) θ^s                                                           (expand)
  (S[y]/(G) over S, lang/MulMat; K0[x] over Q[x] for a number field K0 = Q[θ]). With the transposed
  multiplication matrix T_g[i] : j ↦ coord_i (g θ^j) and N(g) = det_m T_g:
      N(g1 g2) = N(g2) N(g1),                                                                  (norm_mul)
      ι(N(g)) = g · W  for some W ∈ A  (m ≥ 1),                                                (norm_dvd)
      N(ι c) = c^m  when coord_i(θ^j) = δ_ij for j < m.                                       (norm_scalar)
  The proofs are those of lang/MulMat, lang/NormQ, lang/NormScalar with the quotient replaced by the axioms.
    Ssum, CoordSys, coord_zero, Hs, ssum_mul, pwA, Tcol, TM, normA, comb_H, col_mul, norm_mul, comb_w,
    norm_dvd, norm_scalar
  Lean 4 core plus lang/NormScalar; proofs by hand (lib_ring), no axioms.
-/
import lang.NormScalar

namespace NormAbs

open DetChain DetN DetTri
open Found.Mot55 (RHom mapCol mapC det_map)
open MulMat (colsF len_colsF vals_ext peq_cols)
open NormScalar (powK det_diag peq_cols2)
open DetMulN (uv)

variable {S A : Type} (KS : CRing S) (KA : CRing A)

/-- Σ_(s<t) ι(f s) θ^s, in Horner form. -/
def Ssum (ι : S → A) (θ : A) : Nat → (Nat → S) → A
  | 0, _ => KA.zero
  | t + 1, f => KA.add (ι (f 0)) (KA.mul θ (Ssum ι θ t (shc f)))

/-- a coordinate system of rank m for A over S. -/
structure CoordSys where
  ι : RHom KS KA
  θ : A
  m : Nat
  coord : Nat → A → S
  c_add : ∀ i a b, coord i (KA.add a b) = KS.add (coord i a) (coord i b)
  c_scal : ∀ i c w, coord i (KA.mul (ι.f c) w) = KS.mul c (coord i w)
  expand : ∀ z, Ssum KA ι.f θ m (fun s => coord s z) = z

variable {KS KA} (C : CoordSys KS KA)

theorem coord_zero (i : Nat) : C.coord i KA.zero = KS.zero := by
  have e : KA.mul (C.ι.f KS.zero) KA.zero = KA.zero := mul_zero KA _
  have e2 := C.c_scal i KS.zero KA.zero
  rw [e, zero_mul' KS] at e2
  exact e2

/-- Σ_(s<t) f(s) · coord_i (g θ^s). -/
def Hs (i : Nat) : Nat → (Nat → S) → A → S
  | 0, _, _ => KS.zero
  | t + 1, f, g => KS.add (KS.mul (f 0) (C.coord i g)) (Hs i t (shc f) (KA.mul g C.θ))

theorem ssum_mul (i : Nat) : ∀ (t : Nat) (f : Nat → S) (g : A),
    C.coord i (KA.mul g (Ssum KA C.ι.f C.θ t f)) = Hs C i t f g
  | 0, _, g => by
    show C.coord i (KA.mul g KA.zero) = KS.zero
    rw [mul_zero KA]
    exact coord_zero C i
  | t + 1, f, g => by
    have e : KA.mul g (KA.add (C.ι.f (f 0)) (KA.mul C.θ (Ssum KA C.ι.f C.θ t (shc f))))
        = KA.add (KA.mul (C.ι.f (f 0)) g) (KA.mul (KA.mul g C.θ) (Ssum KA C.ι.f C.θ t (shc f))) := by
      lib_ring
    show C.coord i (KA.mul g (KA.add (C.ι.f (f 0)) (KA.mul C.θ (Ssum KA C.ι.f C.θ t (shc f))))) = _
    rw [e, C.c_add, C.c_scal, ssum_mul i t (shc f) (KA.mul g C.θ)]
    rfl

/-- θ^j. -/
def pwA (j : Nat) : A := NormDvd.pw KA C.θ j

/-- the column i of the transposed multiplication matrix: j ↦ coord_i (g θ^j). -/
def Tcol (g : A) (i : Nat) : Nat → S := fun j => C.coord i (KA.mul g (pwA C j))

/-- the transposed multiplication matrix of g. -/
def TM (g : A) : List (Nat → S) := colsF (Tcol C g) C.m

/-- **the norm** N(g) = det T_g. -/
def normA (g : A) : S := det KS C.m (TM C g)

theorem comb_H (i j : Nat) : ∀ (t : Nat) (F : Nat → Nat → S) (g : A),
    comb KS (zipL (DetMulN.vals t (Tcol C g i)) (colsF F t)) j = Hs C i t (fun s => F s j) g
  | 0, _, _ => rfl
  | t + 1, F, g => by
    have e1 : C.coord i (KA.mul g (pwA C 0)) = C.coord i g := by
      have e : KA.mul g (pwA C 0) = g := by
        show KA.mul g KA.one = g
        rw [KA.mul_comm, KA.one_mul]
      rw [e]
    have e2 : DetMulN.vals t (shc (Tcol C g i)) = DetMulN.vals t (Tcol C (KA.mul g C.θ) i) :=
      vals_ext t _ _ (fun l => by
        show C.coord i (KA.mul g (KA.mul (pwA C l) C.θ)) = C.coord i (KA.mul (KA.mul g C.θ) (pwA C l))
        have e : KA.mul g (KA.mul (pwA C l) C.θ) = KA.mul (KA.mul g C.θ) (pwA C l) := by lib_ring
        rw [e])
    show KS.add (KS.mul (C.coord i (KA.mul g (pwA C 0))) (F 0 j))
        (KS.mul KS.one (comb KS (zipL (DetMulN.vals t (shc (Tcol C g i))) (colsF (fun i => F (i + 1)) t)) j))
      = KS.add (KS.mul (F 0 j) (C.coord i g)) (Hs C i t (fun s => F (s + 1) j) (KA.mul g C.θ))
    rw [e1, e2, comb_H i j t (fun i => F (i + 1)) (KA.mul g C.θ)]
    show KS.add (KS.mul (C.coord i g) (F 0 j)) (KS.mul KS.one (Hs C i t (fun s => F (s + 1) j) (KA.mul g C.θ)))
      = KS.add (KS.mul (F 0 j) (C.coord i g)) (Hs C i t (fun s => F (s + 1) j) (KA.mul g C.θ))
    lib_ring

/-- **T_(g1 g2) = T_(g2) T_(g1), column by column.** -/
theorem col_mul (g1 g2 : A) (i j : Nat) :
    Tcol C (KA.mul g1 g2) i j = DetMulN.mulC KS (TM C g2) (Tcol C g1 i) j := by
  have e : KA.mul (KA.mul g1 g2) (pwA C j)
      = KA.mul g1 (Ssum KA C.ι.f C.θ C.m (fun s => C.coord s (KA.mul g2 (pwA C j)))) := by
    rw [C.expand, KA.mul_assoc]
  show C.coord i (KA.mul (KA.mul g1 g2) (pwA C j))
    = comb KS (zipL (DetMulN.vals (colsF (Tcol C g2) C.m).length (Tcol C g1 i)) (colsF (Tcol C g2) C.m)) j
  rw [e, ssum_mul, len_colsF]
  exact (comb_H C i j C.m (Tcol C g2) g1).symm

/-- **N(g1 g2) = N(g2) N(g1).** -/
theorem norm_mul (g1 g2 : A) : normA C (KA.mul g1 g2) = KS.mul (normA C g2) (normA C g1) := by
  show det KS C.m (colsF (Tcol C (KA.mul g1 g2)) C.m)
    = KS.mul (det KS C.m (colsF (Tcol C g2) C.m)) (det KS C.m (colsF (Tcol C g1) C.m))
  rw [det_congr KS C.m _ _ (peq_cols KS C.m (TM C g2) C.m (Tcol C g1)
    (Tcol C (KA.mul g1 g2)) (fun i j => col_mul C g1 g2 i j))]
  exact DetMulN.det_mul KS C.m (TM C g2) (TM C g1) (len_colsF _ _) (len_colsF _ _)

/-- the weighted columns a, aθ, aθ², … of ι(F) sum to a · Ssum. -/
theorem comb_w (j : Nat) : ∀ (t : Nat) (a : A) (F : Nat → Nat → S),
    comb KA (zipL (NormDvd.wL KA C.θ a t) (mapC KS KA C.ι (colsF F t))) j
      = KA.mul a (Ssum KA C.ι.f C.θ t (fun s => F s j))
  | 0, a, _ => by
    show KA.zero = KA.mul a KA.zero
    rw [mul_zero KA]
  | t + 1, a, F => by
    have ih := comb_w j t (KA.mul a C.θ) (fun i => F (i + 1))
    show KA.add (KA.mul a (C.ι.f (F 0 j)))
        (KA.mul KA.one (comb KA (zipL (NormDvd.wL KA C.θ (KA.mul a C.θ) t)
            (mapC KS KA C.ι (colsF (fun i => F (i + 1)) t))) j))
      = KA.mul a (KA.add (C.ι.f (F 0 j)) (KA.mul C.θ (Ssum KA C.ι.f C.θ t (fun s => F (s + 1) j))))
    rw [ih]
    lib_ring

/-- **g divides its norm**: ι(N(g)) = g · W. -/
theorem norm_dvd (m' : Nat) (hm : C.m = m' + 1) (g : A) :
    Exists fun W : A => C.ι.f (normA C g) = KA.mul g W := by
  refine ⟨det KA (m' + 1) ((fun j => pwA C j) :: mapC KS KA C.ι (colsF (fun i => Tcol C g (i + 1)) m')), ?_⟩
  have hlen : (mapC KS KA C.ι (colsF (fun i => Tcol C g (i + 1)) m')).length = m' :=
    (len_map' _ _).trans (len_colsF m' _)
  have hl : (mapCol KS KA C.ι (Tcol C g 0) :: mapC KS KA C.ι (colsF (fun i => Tcol C g (i + 1)) m')).length
      = m' + 1 :=
    congrArg (· + 1) hlen
  have hcond : ∀ j, j < m' + 1 →
      comb KA ((KA.one, mapCol KS KA C.ι (Tcol C g 0)) ::
        zipL (NormDvd.wL KA C.θ C.θ (mapC KS KA C.ι (colsF (fun i => Tcol C g (i + 1)) m')).length)
          (mapC KS KA C.ι (colsF (fun i => Tcol C g (i + 1)) m'))) j
        = KA.mul g (NormDvd.pw KA C.θ j) := by
    intro j _
    rw [hlen]
    have ex := C.expand (KA.mul g (pwA C j))
    rw [hm] at ex
    show KA.add (KA.mul KA.one (C.ι.f (Tcol C g 0 j)))
        (KA.mul KA.one (comb KA (zipL (NormDvd.wL KA C.θ C.θ m')
            (mapC KS KA C.ι (colsF (fun i => Tcol C g (i + 1)) m'))) j))
      = KA.mul g (pwA C j)
    rw [comb_w C j m' C.θ (fun i => Tcol C g (i + 1))]
    have e : KA.add (KA.mul KA.one (C.ι.f (Tcol C g 0 j)))
        (KA.mul KA.one (KA.mul C.θ (Ssum KA C.ι.f C.θ m' (fun s => Tcol C g (s + 1) j))))
        = Ssum KA C.ι.f C.θ (m' + 1) (fun s => C.coord s (KA.mul g (pwA C j))) := by
      show _ = KA.add (C.ι.f (Tcol C g 0 j)) (KA.mul C.θ (Ssum KA C.ι.f C.θ m' (fun s => Tcol C g (s + 1) j)))
      lib_ring
    rw [e, ex]
  show C.ι.f (det KS C.m (colsF (Tcol C g) C.m)) = _
  rw [hm, det_map KS KA C.ι (m' + 1)]
  exact NormDvd.norm_dvd KA (m' + 1) (mapCol KS KA C.ι (Tcol C g 0))
    (mapC KS KA C.ι (colsF (fun i => Tcol C g (i + 1)) m')) hl C.θ g hcond

/-- **N(ι(c)) = c^m**, when coord_i(θ^j) = δ_ij for j < m. -/
theorem norm_scalar (hpw : ∀ i j, j < C.m → C.coord i (pwA C j) = uv KS j i) (c : S) :
    normA C (C.ι.f c) = powK KS c C.m := by
  show det KS C.m (colsF (Tcol C (C.ι.f c)) C.m) = _
  rw [det_congr KS C.m _ _ (peq_cols2 C.m C.m (Tcol C (C.ι.f c)) (fun i j => KS.mul c (uv KS j i))
    (fun i j _ hj => by
      show C.coord i (KA.mul (C.ι.f c) (pwA C j)) = _
      rw [C.c_scal, hpw i j hj]))]
  exact det_diag KS c C.m

end NormAbs

#print axioms NormAbs.coord_zero
#print axioms NormAbs.ssum_mul
#print axioms NormAbs.comb_H
#print axioms NormAbs.col_mul
#print axioms NormAbs.norm_mul
#print axioms NormAbs.comb_w
#print axioms NormAbs.norm_dvd
#print axioms NormAbs.norm_scalar
