/-
  ym/HeatTube — T45, G44 (second exact piece): decimation acts on relative deviations from the heat kernel by 4th powers:
  if a_n = (n+1) q^{n(n+2)} · r_n then decM a = (n+1) (q⁴)^{n(n+2)} · r_n⁴. So the heat tube's ratio list is just
  raised to the 4th power by decimation (s ↦ 4s); only bond moving can move it. Lean 4 core only, no axioms.
-/
import ym.HeatDec

namespace HeatTube

open YMChain LinkIntegral SU2Char MigdalCone HeatDec

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- heat-kernel list times ratios r: entries (n+1) q^{n(n+2)} r_n from index m -/
def heatR (q : R) : Nat → List R → List R
  | _, [] => []
  | m, r :: rs => K.mul (K.mul (cN K (m + 1)) (pwR K q (m * (m + 2)))) r :: heatR q (m + 1) rs

/-- 4th power of each ratio -/
def pw4L : List R → List R
  | [] => []
  | r :: rs => pwR K r 4 :: pw4L rs

theorem len_pw4 : ∀ rs : List R, (pw4L K rs).length = rs.length
  | [] => rfl
  | _ :: rs => congrArg Nat.succ (len_pw4 rs)

/-- **decimation on the heat tube**: ratios go to their 4th powers, q ↦ q⁴ -/
theorem decM_heatR (h10 : K.one ≠ K.zero) (h1 : O.le K.zero K.one) (q : R) :
    ∀ m rs, decM K O F m (heatR K q m rs) = heatR K (pwR K q 4) m (pw4L K rs)
  | _, [] => rfl
  | m, r :: rs => by
    show K.mul (pwR K (K.mul (K.mul (cN K (m + 1)) (pwR K q (m * (m + 2)))) r) 4) (pwR K (F.inv (cN K (m + 1))) 3) :: _
      = K.mul (K.mul (cN K (m + 1)) (pwR K (pwR K q 4) (m * (m + 2)))) (pwR K r 4) :: _
    rw [decM_heatR h10 h1 q (m + 1) rs]
    congr 1
    have ne : cN K (m + 1) ≠ K.zero := IdThmR.cN_pos K O h1 h10 m
    have hi := F.mul_inv _ ne
    rw [pw_mul_pw, pw_mul_pw, Migdal.pw_pw, Migdal.pw_pw, show m * (m + 2) * 4 = 4 * (m * (m + 2)) by lib_nat]
    generalize pwR K q (4 * (m * (m + 2))) = X
    generalize pwR K r 4 = Y
    generalize F.inv (cN K (m + 1)) = ic at hi ⊢
    generalize cN K (m + 1) = c at hi ⊢
    show K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one c) c) c) c) X) Y) (K.mul (K.mul (K.mul K.one ic) ic) ic)
      = K.mul (K.mul c X) Y
    have e : K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one c) c) c) c) X) Y) (K.mul (K.mul (K.mul K.one ic) ic) ic)
        = K.mul (K.mul (K.mul c X) Y) (K.mul (K.mul (K.mul c ic) (K.mul c ic)) (K.mul c ic)) := by lib_ring
    rw [e, hi]; lib_ring

/-- ratio 1 everywhere recovers HeatDec (pure heat kernel stays heat kernel) -/
def ones : Nat → List R
  | 0 => []
  | L + 1 => K.one :: ones L

theorem pw4_ones : ∀ L, pw4L K (ones K L) = ones K L
  | 0 => rfl
  | L + 1 => by
    show pwR K K.one 4 :: pw4L K (ones K L) = K.one :: ones K L
    rw [SU2Strong4D.pw_one, pw4_ones L]

theorem decM_heat_ones (h10 : K.one ≠ K.zero) (h1 : O.le K.zero K.one) (q : R) (m L : Nat) :
    decM K O F m (heatR K q m (ones K L)) = heatR K (pwR K q 4) m (ones K L) := by
  rw [decM_heatR K O F h10 h1, pw4_ones]

/-- every ratio lies in [lo, hi] -/
def inTube (lo hi : R) : List R → Prop
  | [] => True
  | r :: rs => (O.le lo r ∧ O.le r hi) ∧ inTube lo hi rs

/-- 4th powers keep a nonnegative tube: [lo, hi] ↦ [lo⁴, hi⁴] -/
theorem pw4_tube (h1 : O.le K.zero K.one) (lo hi : R) (hlo : O.le K.zero lo) :
    ∀ rs, inTube K O lo hi rs → inTube K O (pwR K lo 4) (pwR K hi 4) (pw4L K rs)
  | [] => fun _ => True.intro
  | r :: rs => fun h =>
    ⟨⟨SU2Strong4D.pw_mono K O h1 lo r hlo h.1.1 4,
      SU2Strong4D.pw_mono K O h1 r hi (O.le_trans _ _ _ hlo h.1.1) h.1.2 4⟩,
     pw4_tube h1 lo hi hlo rs h.2⟩

/-- **decimation maps the heat tube T(q; lo, hi) into T(q⁴; lo⁴, hi⁴)** -/
theorem decM_tube (h10 : K.one ≠ K.zero) (h1 : O.le K.zero K.one) (q lo hi : R) (hlo : O.le K.zero lo)
    (m : Nat) (rs : List R) (h : inTube K O lo hi rs) :
    ∃ rs', decM K O F m (heatR K q m rs) = heatR K (pwR K q 4) m rs' ∧
      inTube K O (pwR K lo 4) (pwR K hi 4) rs' ∧ rs'.length = rs.length :=
  ⟨pw4L K rs, decM_heatR K O F h10 h1 q m rs, pw4_tube K O h1 lo hi hlo rs h, len_pw4 K rs⟩

end HeatTube

#print axioms HeatTube.decM_heatR
#print axioms HeatTube.decM_heat_ones
#print axioms HeatTube.pw4_ones
#print axioms HeatTube.len_pw4
#print axioms HeatTube.pw4_tube
#print axioms HeatTube.decM_tube
