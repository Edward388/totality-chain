/-
  ym/RPGram — T45, G42: one Gram list for the whole Migdal-flow plaquette weight. For s ≥ 0 and cf ≥ 0 the list
  LW = [(s, 1)] ++ Σ_n (s·cf_n) · LK_n has nonnegative coefficients and its kernel is s + s·Σ_{n≥1} cf_n χ_n(2x·y) on unit
  quaternions; hence YMChain.block_rp applies: the block-spin step preserves reflection positivity for flowed weights.
  Lean 4 core only, no axioms.
-/
import ym.RPFlow
import ym.WilsonGram

namespace RPGram

open DetChain YMChain CxPair RPDot RPChi WilsonGram

variable {R : Type} (K : CRing R) (O : ORing K) (F : OField.OF K O)

/-- Gram list for dot m cf χ -/
def LD (m : Nat) : List R → List (R × (SU R → R))
  | [] => []
  | c :: cf => scaleG K c (LK K O F m (LibSum.rng (m + 1))) ++ LD (m + 1) cf

theorem ker_LD (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x y : SU R) (hx : snrm K x = K.one) (hy : snrm K y = K.one) :
    ∀ (m : Nat) (cf : List R), ker K (LD K O F m cf) x y = SU2Char.dot K m cf (fun n => chiK K n x y)
  | _, [] => rfl
  | m, c :: cf => by
    show ker K (scaleG K c (LK K O F m (LibSum.rng (m + 1))) ++ LD K O F (m + 1) cf) x y = K.add (K.mul c (chiK K m x y)) _
    rw [ker_app, ker_scale, ker_LD h1 h10 x y hx hy (m + 1) cf, ker_LK]
    have g := GramChi.gram_chi K O F h1 h10 x y hx hy m
    unfold chiK; rw [g]; rfl

theorem allNN_LD (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) :
    ∀ (m : Nat) (cf : List R), (∀ c, memL c cf → O.le K.zero c) → AllNN K (Pos K O) (LD K O F m cf)
  | _, [], _ => trivial
  | m, c :: cf, hc => allNN_app' K (Pos K O) _ _
      (allNN_scale K (Pos K O) c (hc c (Or.inl rfl)) _ (allNN_LK K O F h1 h10 m _ (fun k hk => LibBinom.mem_rng hk)))
      (allNN_LD h1 h10 (m + 1) cf (fun c' h' => hc c' (Or.inr h')))

/-- Gram list of the plaquette weight s + s·dot 1 cf χ -/
def LW (s : R) (cf : List R) : List (R × (SU R → R)) := scaleG K s (oneG K ++ LD K O F 1 cf)

theorem ker_LW (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (s : R) (cf : List R) (x y : SU R)
    (hx : snrm K x = K.one) (hy : snrm K y = K.one) :
    ker K (LW K O F s cf) x y = K.add s (K.mul s (SU2Char.dot K 1 cf (fun n => chiK K n x y))) := by
  unfold LW
  rw [ker_scale, ker_app, ker_one, ker_LD K O F h1 h10 x y hx hy]; lib_ring

theorem allNN_LW (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (s : R) (hs : O.le K.zero s) (cf : List R)
    (hc : ∀ c, memL c cf → O.le K.zero c) : AllNN K (Pos K O) (LW K O F s cf) :=
  allNN_scale K (Pos K O) s hs _ (allNN_app' K (Pos K O) _ _ (allNN_one K (Pos K O)) (allNN_LD K O F h1 h10 1 cf hc))

/-- **block-spin step preserves reflection positivity for the flowed weight** (cone ⇒ cf ≥ 0) -/
theorem block_rp_flow {Y : Type} (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (r : R) (cf : List R)
    (hcf : ConeBound.Bd K O r 0 (K.one :: cf)) (s : R) (hs : O.le K.zero s) (Bl : SU R → Y) (Gf : Y → R)
    (xs : List (SU R)) (hu : ∀ x, memL x xs → snrm K x = K.one) :
    O.le K.zero (sumK K (fun x => sumK K (fun y => K.mul (K.mul (Gf (Bl x)) (Gf (Bl y)))
      (K.add s (K.mul s (SU2Char.dot K 1 cf (fun n => chiK K n x y))))) xs) xs) := by
  have hc : ∀ c, memL c cf → O.le K.zero c := fun c h => ConeBound.Bd_nn K O r 0 _ hcf c (Or.inr h)
  have b := block_rp K (Pos K O) Bl Gf xs (LW K O F s cf) (allNN_LW K O F h1 h10 s hs cf hc)
  rw [ChangeVar2D.sumK_ext_mem K _ _ xs (fun x hx => ChangeVar2D.sumK_ext_mem K _ _ xs (fun y hy => by
    show K.mul _ (ker K _ x y) = _; rw [ker_LW K O F h1 h10 s cf x y (hu x hx) (hu y hy)]))] at b
  exact b

end RPGram

#print axioms RPGram.ker_LW
#print axioms RPGram.block_rp_flow
