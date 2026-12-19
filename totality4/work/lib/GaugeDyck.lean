/-
  lib/GaugeDyck.lean — T46 shared library: Dyck's theorem for finite gauge theory, one handle and one crosscap equal
  three crosscaps (lib/GaugeGenus, lib/GaugeCross), and the cube law of the Frobenius-Schur sum.
    word         p p q q r r = a b a⁻¹ b⁻¹ c c for p = a u⁻¹, q = p⁻¹ u b u⁻¹, r = u, u = b⁻¹ c
    dyck         Σ_(p,q,r) f(p² q² r² x) = Σ_(a,b,c) f([a, b] c² x) for every function f
    dyck_genus   g handles and k + 1 crosscaps equal 2 g + k + 1 crosscaps, for every function f
    kap_cube     κ_s³ = λ_s κ_s
    fs_cube      T³ = |G|² T for T = Σ_a χ_s(a a)
    dyck_check   spot check
  dyck and dyck_genus use no characters.
  Any commutative semiring. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaugeCross

namespace LibGaugeDyck
open LibSum LibSemi LibGS LibLegSum LibGroupConv LibGauge2DFin LibGaugeGenus LibGaugeCross

variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G) (els : List G)

theorem canc (a b : G) : Gp.mul (Gp.inv a) (Gp.mul a b) = b := by rw [← Gp.assoc, Gp.inv_mul, Gp.one_mul]
theorem canc' (a b : G) : Gp.mul a (Gp.mul (Gp.inv a) b) = b := by rw [← Gp.assoc, Gp.mul_inv, Gp.one_mul]

/-- The change of variables, as a word identity. -/
theorem word (a b c x : G) :
    let u := Gp.mul (Gp.inv b) c
    let p := Gp.mul a (Gp.inv u)
    let q := Gp.mul (Gp.inv p) (Gp.mul u (Gp.mul b (Gp.inv u)))
    Gp.mul (Gp.mul p p) (Gp.mul (Gp.mul q q) (Gp.mul (Gp.mul u u) x))
      = Gp.mul (Gp.mul (Gp.mul a b) (Gp.inv a)) (Gp.mul (Gp.inv b) (Gp.mul (Gp.mul c c) x)) := by
  intro u p q
  have e1 : ∀ z, Gp.mul p (Gp.mul q z) = Gp.mul u (Gp.mul b (Gp.mul (Gp.inv u) z)) := fun z => by
    show Gp.mul p (Gp.mul (Gp.mul (Gp.inv p) _) z) = _
    rw [Gp.assoc (Gp.inv p), canc' Gp, Gp.assoc u, Gp.assoc b]
  have e2 : ∀ z, Gp.mul q (Gp.mul u z) = Gp.mul (Gp.inv p) (Gp.mul u (Gp.mul b z)) := fun z => by
    show Gp.mul (Gp.mul (Gp.inv p) _) _ = _
    rw [Gp.assoc (Gp.inv p), Gp.assoc u, Gp.assoc b, canc Gp]
  have e3 : ∀ z, Gp.mul (Gp.inv p) z = Gp.mul u (Gp.mul (Gp.inv a) z) := fun z => by
    have h : Gp.mul p (Gp.mul u (Gp.mul (Gp.inv a) z)) = z := by
      show Gp.mul (Gp.mul a (Gp.inv u)) _ = _
      rw [Gp.assoc, canc Gp, canc' Gp]
    exact (congrArg (Gp.mul (Gp.inv p)) h).symm.trans (canc Gp p _)
  have e4 : ∀ z, Gp.mul b (Gp.mul u z) = Gp.mul c z := fun z => by
    show Gp.mul b (Gp.mul (Gp.mul (Gp.inv b) c) z) = _
    rw [Gp.assoc, canc' Gp]
  have e5 : ∀ z, Gp.mul p (Gp.mul u z) = Gp.mul a z := fun z => by
    show Gp.mul (Gp.mul a (Gp.inv u)) _ = _
    rw [Gp.assoc, canc Gp]
  rw [Gp.assoc p p, Gp.assoc q q, Gp.assoc u u, e1, e2, e3, canc Gp, e5, e4]
  show Gp.mul a (Gp.mul b (Gp.mul (Gp.inv a) (Gp.mul (Gp.mul (Gp.inv b) c) (Gp.mul c x)))) = _
  rw [Gp.assoc (Gp.inv b), Gp.assoc c c, Gp.assoc, Gp.assoc]

section Moves
variable [DecidableEq G] (hall : ∀ z, OneHotK K els z)

include hall in
theorem shl (u : G) (f : G → R) : sum K f els = sum K (fun y => f (Gp.mul u y)) els :=
  (reindex_bij K els hall (fun y => Gp.mul u y) (fun y => Gp.mul (Gp.inv u) y) (fun y => canc' Gp u y) (fun y => canc Gp u y) f).symm

include hall in
theorem shr (u : G) (f : G → R) : sum K f els = sum K (fun y => f (Gp.mul y u)) els :=
  (reindex_bij K els hall (fun y => Gp.mul y u) (fun y => Gp.mul y (Gp.inv u))
    (fun y => by rw [Gp.assoc, Gp.inv_mul, Gp.mul_one]) (fun y => by rw [Gp.assoc, Gp.mul_inv, Gp.mul_one]) f).symm

/-- Triple sum. -/
def T (F : G → G → G → R) : R := sum K (fun c => sum K (fun b => sum K (fun a => F a b c) els) els) els

omit [DecidableEq G] in
theorem T_b (F F' : G → G → G → R) (h : ∀ a c, sum K (fun b => F a b c) els = sum K (fun b => F' a b c) els) : T K els F = T K els F' :=
  sum_ext K _ _ (fun c => by
    rw [sum_swap K (fun b a => F a b c), sum_swap K (fun b a => F' a b c)]
    exact sum_ext K _ _ (fun a => h a c) els) els

omit [DecidableEq G] in
theorem T_c (F F' : G → G → G → R) (h : ∀ a b, sum K (fun c => F a b c) els = sum K (fun c => F' a b c) els) : T K els F = T K els F' := by
  unfold T
  rw [sum_swap K (fun c b => sum K (fun a => F a b c) els), sum_swap K (fun c b => sum K (fun a => F' a b c) els)]
  refine sum_ext K _ _ (fun b => ?_) els
  rw [sum_swap K (fun c a => F a b c), sum_swap K (fun c a => F' a b c)]
  exact sum_ext K _ _ (fun a => h a b) els

include hall in
/-- The change of variables inside a triple sum. -/
theorem T_move (F : G → G → G → R) : T K els F = T K els (fun a b c =>
    let u := Gp.mul (Gp.inv b) c
    let p := Gp.mul a (Gp.inv u)
    F p (Gp.mul (Gp.inv p) (Gp.mul u (Gp.mul b (Gp.inv u)))) u) := by
  refine (T_b K els F (fun a b c => F a (Gp.mul (Gp.inv a) b) c) (fun a c => shl K Gp els hall (Gp.inv a) (fun b => F a b c))).trans ?_
  refine (sum_ext K _ _ (fun c => sum_ext K _ _ (fun b => shr K Gp els hall (Gp.inv c) (fun a => F a (Gp.mul (Gp.inv a) b) c)) els) els).trans ?_
  refine (T_b K els (fun a b c => F (Gp.mul a (Gp.inv c)) (Gp.mul (Gp.inv (Gp.mul a (Gp.inv c))) b) c) _
    (fun a c => (shl K Gp els hall c _).trans (shr K Gp els hall (Gp.inv c) _))).trans ?_
  exact T_c K els _ _ (fun a b => shl K Gp els hall (Gp.inv b) _)

include hall in
/-- **Dyck's theorem: three crosscaps are one handle and one crosscap.** -/
theorem dyck (f : G → R) (x : G) : Cr K Gp els f 3 x = Cr K Gp els (S K Gp els f 1) 1 x := by
  refine (T_move K Gp els hall (fun p q r => f (Gp.mul (Gp.mul p p) (Gp.mul (Gp.mul q q) (Gp.mul (Gp.mul r r) x))))).trans ?_
  show _ = sum K (fun c => sum K (fun a => sum K (fun b =>
    f (Gp.mul (Gp.mul (Gp.mul a b) (Gp.inv a)) (Gp.mul (Gp.inv b) (Gp.mul (Gp.mul c c) x)))) els) els) els
  refine sum_ext K _ _ (fun c => ?_) els
  rw [sum_swap K (fun a b => f (Gp.mul (Gp.mul (Gp.mul a b) (Gp.inv a)) (Gp.mul (Gp.inv b) (Gp.mul (Gp.mul c c) x))))]
  exact sum_ext K _ _ (fun b => sum_ext K _ _ (fun a => congrArg f (word Gp a b c x)) els) els

omit [DecidableEq G] in
theorem Cr_add (f : G → R) (j : Nat) : ∀ k x, Cr K Gp els (Cr K Gp els f j) k x = Cr K Gp els f (j + k) x
  | 0, _ => rfl
  | k + 1, _ => sum_ext K _ _ (fun _ => Cr_add f j k _) els

include hall in
theorem dyck_one (f : G → R) : ∀ g x, Cr K Gp els (S K Gp els f g) 1 x = Cr K Gp els f (2 * g + 1) x
  | 0, _ => rfl
  | g + 1, x => by
    show Cr K Gp els (S K Gp els (S K Gp els f g) 1) 1 x = Cr K Gp els f (2 * g + 1 + 2) x
    rw [← dyck K Gp els hall, ← Cr_add K Gp els f (2 * g + 1) 2 x]
    exact (Cr_add K Gp els (S K Gp els f g) 1 2 x).symm.trans (Cr_congr K Gp els _ _ (dyck_one f g) 2 x)

include hall in
/-- **g handles and k + 1 crosscaps are 2 g + 1 + k crosscaps.** -/
theorem dyck_genus (f : G → R) (g k : Nat) (x : G) :
    Cr K Gp els (S K Gp els f g) (1 + k) x = Cr K Gp els f (2 * g + 1 + k) x := by
  rw [← Cr_add, ← Cr_add]
  exact Cr_congr K Gp els _ _ (dyck_one K Gp els hall f g) k x

end Moves

section Surface
variable [DecidableEq G] (hall : ∀ z, OneHotK K els z) {J : Type} [DecidableEq J] (lr : List J)
  (χ : J → G → R) (d : J → R)
  (cc : ∀ s, s ∈ lr → ∀ r x, K.mul (d s) (conv K Gp els (χ r) (χ s) x)
      = K.mul (indK K (decide (r = s))) (K.mul (sum K (fun _ => K.one) els) (χ s x)))
  (av : ∀ s, s ∈ lr → ∀ a y, K.mul (d s) (sum K (fun b => χ s (Gp.mul (Gp.mul (Gp.mul b a) (Gp.inv b)) y)) els)
      = K.mul (sum K (fun _ => K.one) els) (K.mul (χ s a) (χ s y)))
  (sq : ∀ s, s ∈ lr → ∀ y, K.mul (d s) (sum K (fun a => χ s (Gp.mul (Gp.mul a a) y)) els)
      = K.mul (sum K (fun a => χ s (Gp.mul a a)) els) (χ s y))
  (iv : J → R) (hi : ∀ s, s ∈ lr → K.mul (iv s) (d s) = K.one) (h1 : ∀ r, χ r Gp.one = d r)

include hall cc av sq hi h1 in
/-- **Cube law for the crosscap eigenvalue.** -/
theorem kap_cube (s : J) (hs : s ∈ lr) :
    ipw K (kap K Gp els χ iv s) 3 = K.mul (lam K els iv s) (kap K Gp els χ iv s) := by
  have e := dyck K Gp els hall (χ s) Gp.one
  rw [Cr_chr K Gp els lr χ d sq iv hi s hs 3, Cr_congr K Gp els _ _ (eig_iv K Gp els lr χ d cc av iv hi s hs) 1, Cr_smul,
    Cr_chr K Gp els lr χ d sq iv hi s hs 1, h1, ← K.mul_assoc] at e
  have f := congrArg (fun z => K.mul z (iv s)) e
  have c : ∀ z, K.mul (K.mul z (d s)) (iv s) = z := fun z => by
    rw [K.mul_assoc, K.mul_comm (d s), hi s hs, K.mul_comm, K.one_mul]
  have f' : K.mul (K.mul _ (d s)) (iv s) = K.mul (K.mul _ (d s)) (iv s) := f
  rw [c, c] at f'
  rw [f']
  exact congrArg (K.mul _) (K.one_mul _)

include hall cc av sq hi h1 in
/-- **Cube law for the Frobenius-Schur sum: T³ = |G|² T.** -/
theorem fs_cube (s : J) (hs : s ∈ lr) :
    let t := sum K (fun a => χ s (Gp.mul a a)) els
    let N := sum K (fun _ => K.one) els
    K.mul (K.mul t t) t = K.mul (K.mul N N) t := by
  intro t N
  have e := kap_cube K Gp els hall lr χ d cc av sq iv hi h1 s hs
  have hd : ∀ z, K.mul (d s) (K.mul (iv s) z) = z := fun z => by rw [← K.mul_assoc, K.mul_comm (d s), hi s hs, K.one_mul]
  have e' : K.mul (K.mul (K.mul K.one (K.mul (iv s) t)) (K.mul (iv s) t)) (K.mul (iv s) t)
      = K.mul (K.mul (K.mul N (iv s)) (K.mul N (iv s))) (K.mul (iv s) t) := e
  have pull : ∀ a b c : R, K.mul (K.mul (K.mul (iv s) a) (K.mul (iv s) b)) (K.mul (iv s) c)
      = K.mul (iv s) (K.mul (iv s) (K.mul (iv s) (K.mul (K.mul a b) c))) := fun a b c => by
    generalize iv s = i
    rw [K.mul_assoc i a, mul_left_comm' K a i b, K.mul_assoc i, K.mul_assoc i, mul_left_comm' K (K.mul a b) i c]
  rw [K.one_mul, K.mul_comm N (iv s), pull, pull] at e'
  have e2 := congrArg (fun z => K.mul (d s) (K.mul (d s) (K.mul (d s) z))) e'
  have e3 : K.mul (d s) (K.mul (d s) (K.mul (d s) (K.mul (iv s) (K.mul (iv s) (K.mul (iv s) (K.mul (K.mul t t) t))))))
      = K.mul (d s) (K.mul (d s) (K.mul (d s) (K.mul (iv s) (K.mul (iv s) (K.mul (iv s) (K.mul (K.mul N N) t)))))) := e2
  rw [hd, hd, hd, hd, hd, hd] at e3
  exact e3

end Surface

/-- **Spot check in the group of order two.** -/
theorem dyck_check : Cr natS two [true, false] (S natS two [true, false] (fun x => indK natS (decide (x = false))) 1) 1 false
    = Cr natS two [true, false] (fun x => indK natS (decide (x = false))) 3 false := by decide

end LibGaugeDyck

#print axioms LibGaugeDyck.canc
#print axioms LibGaugeDyck.canc'
#print axioms LibGaugeDyck.word
#print axioms LibGaugeDyck.shl
#print axioms LibGaugeDyck.shr
#print axioms LibGaugeDyck.T_b
#print axioms LibGaugeDyck.T_c
#print axioms LibGaugeDyck.T_move
#print axioms LibGaugeDyck.dyck
#print axioms LibGaugeDyck.Cr_add
#print axioms LibGaugeDyck.dyck_one
#print axioms LibGaugeDyck.dyck_genus
#print axioms LibGaugeDyck.kap_cube
#print axioms LibGaugeDyck.fs_cube
#print axioms LibGaugeDyck.dyck_check
