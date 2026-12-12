/-
  HeckeChain.lean
  Hecke relations (link 67).

  Lean 4 core plus the earlier work/ files (ESChain for the 11a series and
  `primes200`). Proofs are hand-written terms and plain rewriting; no omega /
  simp / ring / decide / norm_num / linarith. Concrete numbers use `rfl`.

  General part: in any commutative semiring given by its operations and laws
  (`CSR`), `s r = Σ_{i=0}^{r} α^i β^(r-i)` satisfies, for every r,
      s (r+2) + αβ · s r = (α+β) · s (r+1).
  This is the Hecke recursion for T(p^r) with α+β = τ(p), αβ = p^11
  (weight 12) or α+β = a_p, αβ = p (weight 2).

  Numeric part: τ(n) for n ≤ 200 from Δ = q Π (1-q^n)^24, computed by Int list
  products as (Π (1-q^n)^3)^8, with each partial product checked against a
  literal checkpoint by `rfl` (one big `rfl` is too slow); multiplicativity, the prime-power recursion and the bound
  τ(p)^2 ≤ 4p^11 are checked with `rfl`; the same three for the 11a form.

  Proved here:
    add_zero', one_mul', right_distrib'          derived laws
    sumR_ext, sumR_shift, mul_sumR               finite sums in a CSR
    s_succ                                       s (r+1) = β^(r+1) + α · s r
    hecke_rec                                    s (r+2) + αβ s r = (α+β) s (r+1)
    natCSR, hecke_rec_nat                        the Nat instance
    e3_eq, step6 … step24                        checkpoints Π (1-q^n)^(3k)
    deltaList_eq                                 (Π (1-q^n)^3)^8 = tauTable
    tau_values                                   τ(2), τ(3), τ(4), τ(6)
    tau_mult, tau_hecke, tau_ramanujan           the three checks for Δ
    a11List_eq, a11_values, a11_mult, a11_hecke, a11_ramanujan   the three checks for 11a
-/
import ESChain

namespace HeckeChain
open FTAChain

/-! ## A commutative semiring, given by its operations and laws -/

structure CSR (R : Type) where
  add : R → R → R
  mul : R → R → R
  zero : R
  one : R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  mul_zero : ∀ a, mul a zero = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

section General
variable {R : Type} (K : CSR R)

theorem add_zero' (a : R) : K.add a K.zero = a := (K.add_comm a K.zero).trans (K.zero_add a)

theorem one_mul' (a : R) : K.mul K.one a = a := (K.mul_comm K.one a).trans (K.mul_one a)

theorem right_distrib' (a b c : R) : K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm (K.add a b) c, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

/-- `a^n`. -/
def pw (a : R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (pw a n) a

/-- `Σ_{k<n} f k`. -/
def sumR : Nat → (Nat → R) → R
  | 0, _ => K.zero
  | n + 1, f => K.add (sumR n f) (f n)

theorem sumR_ext : ∀ (n : Nat) (f g : Nat → R), (∀ k, f k = g k) → sumR K n f = sumR K n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show K.add (sumR K n f) (f n) = K.add (sumR K n g) (g n)
    rw [sumR_ext n f g h, h n]

theorem sumR_shift : ∀ (n : Nat) (f : Nat → R),
    sumR K (n + 1) f = K.add (f 0) (sumR K n (fun k => f (k + 1)))
  | 0, f => by
    show K.add K.zero (f 0) = K.add (f 0) K.zero
    rw [K.zero_add, add_zero']
  | n + 1, f => by
    show K.add (sumR K (n + 1) f) (f (n + 1))
      = K.add (f 0) (K.add (sumR K n (fun k => f (k + 1))) (f (n + 1)))
    rw [sumR_shift n f, K.add_assoc]

theorem mul_sumR (c : R) : ∀ (n : Nat) (f : Nat → R),
    K.mul c (sumR K n f) = sumR K n (fun k => K.mul c (f k))
  | 0, _ => K.mul_zero c
  | n + 1, f => by
    show K.mul c (K.add (sumR K n f) (f n)) = K.add (sumR K n (fun k => K.mul c (f k))) (K.mul c (f n))
    rw [K.left_distrib, mul_sumR c n f]

/-- `s r = Σ_{i=0}^{r} α^i β^(r-i)`. -/
def s (a b : R) (r : Nat) : R := sumR K (r + 1) (fun i => K.mul (pw K a i) (pw K b (r - i)))

theorem s_succ (a b : R) (r : Nat) : s K a b (r + 1) = K.add (pw K b (r + 1)) (K.mul a (s K a b r)) := by
  show sumR K (r + 1 + 1) (fun i => K.mul (pw K a i) (pw K b (r + 1 - i))) = _
  rw [sumR_shift]
  show K.add (K.mul K.one (pw K b (r + 1)))
    (sumR K (r + 1) (fun k => K.mul (pw K a (k + 1)) (pw K b (r + 1 - (k + 1))))) = _
  rw [one_mul']
  have e : sumR K (r + 1) (fun k => K.mul (pw K a (k + 1)) (pw K b (r + 1 - (k + 1))))
      = sumR K (r + 1) (fun k => K.mul a (K.mul (pw K a k) (pw K b (r - k)))) :=
    sumR_ext K (r + 1) _ _ (fun k => by
      rw [Nat.succ_sub_succ]
      show K.mul (K.mul (pw K a k) a) (pw K b (r - k)) = _
      rw [K.mul_comm (pw K a k) a, K.mul_assoc])
  rw [e, ← mul_sumR]
  rfl

/-- **Hecke recursion.** For every r:
    `s (r+2) + αβ · s r = (α+β) · s (r+1)`. -/
theorem hecke_rec (a b : R) (r : Nat) :
    K.add (s K a b (r + 2)) (K.mul (K.mul a b) (s K a b r)) = K.mul (K.add a b) (s K a b (r + 1)) := by
  have h1 : s K a b (r + 2) = K.add (K.mul (pw K b (r + 1)) b) (K.mul a (s K a b (r + 1))) :=
    s_succ K a b (r + 1)
  have h3 : K.mul b (s K a b (r + 1))
      = K.add (K.mul b (pw K b (r + 1))) (K.mul b (K.mul a (s K a b r))) := by
    rw [s_succ K a b r, K.left_distrib]
  rw [h1, right_distrib' K a b, h3, K.mul_comm (pw K b (r + 1)) b, K.mul_comm a b,
    K.mul_assoc b a, K.add_comm (K.mul b (pw K b (r + 1))) (K.mul a (s K a b (r + 1))),
    K.add_assoc]

end General

/-! ## The Nat instance -/

def natCSR : CSR Nat where
  add := Nat.add
  mul := Nat.mul
  zero := 0
  one := 1
  add_assoc := nadd_assoc
  add_comm := nadd_comm
  zero_add := nzero_add
  mul_assoc := fun a b c => nmul_assoc a b c
  mul_comm := nmul_comm
  mul_one := nmul_one
  mul_zero := fun _ => rfl
  left_distrib := fun a b c => nleft_distrib a b c

theorem hecke_rec_nat (a b r : Nat) :
    s natCSR a b (r + 2) + a * b * s natCSR a b r = (a + b) * s natCSR a b (r + 1) :=
  hecke_rec natCSR a b r

theorem s_nat_values : s natCSR 2 3 0 = 1 ∧ s natCSR 2 3 1 = 5 ∧ s natCSR 2 3 2 = 19 :=
  ⟨rfl, rfl, rfl⟩

/-! ## Δ = q Π (1-q^n)^24 -/

/-- Pointwise sum of coefficient lists. -/
def zadd : List Int → List Int → List Int
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: zadd as bs

def scale (c : Int) : List Int → List Int
  | [] => []
  | b :: bs => c * b :: scale c bs

/-- Add `x · b` to `rest`; nothing is computed when `x = 0`. -/
def rowAdd : Int → List Int → List Int → List Int
  | Int.ofNat 0, _, rest => rest
  | Int.ofNat (k + 1), b, rest => zadd (scale (Int.ofNat (k + 1)) b) rest
  | Int.negSucc k, b, rest => zadd (scale (Int.negSucc k) b) rest

/-- Product of power series, keeping the first `N` coefficients. -/
def pmulN : Nat → List Int → List Int → List Int
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | N + 1, x :: xs, b => rowAdd x (b.take (N + 1)) (0 :: pmulN N xs b)

/-- Multiply by `Π_{n=1}^{N} (1 - q^n)^3`. -/
def prodE3 : Nat → List Int → List Int
  | 0, l => l
  | n + 1, l => prodE3 n (ESChain.mul1m (n + 1) (ESChain.mul1m (n + 1) (ESChain.mul1m (n + 1) l)))

/-- `Π_{n≥1} (1-q^n)^3` up to `q^(200-1)`. -/
def e3 : List Int := prodE3 200 (ESChain.oneS 200)

/-- Multiply by `Π (1-q^n)^3`. -/
def mulE3 (l : List Int) : List Int := pmulN 200 e3 l

/-- `Π_{n≥1} (1-q^n)^24 = (Π (1-q^n)^3)^8` up to `q^(200-1)`. -/
def delta24 : List Int := mulE3 (mulE3 (mulE3 (mulE3 (mulE3 (mulE3 (mulE3 e3))))))

/-! Checkpoints `Π (1-q^n)^(3k)`, k = 1..8. -/

def L3 : List Int :=
  [1, -3, 0, 5, 0, 0, -7, 0, 0, 0, 9, 0, 0, 0, 0, -11, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, -15,
   0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, -19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, -23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, -27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   -31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, -35, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, -39, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def L6 : List Int :=
  [1, -6, 9, 10, -30, 0, 11, 42, 0, -70, 18, -54, 49, 90, 0, -22, -60, 0, -110, 0, 81, 180, -78,
   0, 130, -198, 0, -182, -30, 90, 121, 84, 0, 0, 210, 0, -252, -102, -270, 170, 0, 0, -69, 330,
   0, -38, 420, 0, -190, -390, 0, -108, 0, 0, 0, -300, 99, 442, 210, 0, 418, -294, 0, 0, -510,
   378, -540, 138, 0, -230, -462, 0, 611, 570, 0, 0, 132, 0, 50, -150, 0, 110, 0, -630, -350, 0,
   0, -598, 450, 0, 361, 660, 162, -550, 420, 0, 0, 378, 0, 650, -798, -486, -782, 0, 0, 58, -330,
   0, 290, 0, 441, 468, -702, 0, 850, 522, 0, 0, 0, 810, -700, -780, 0, -1260, 0, 0, 1188, -918,
   0, 0, -558, 0, 529, 180, 0, 682, 1092, -198, 0, 330, 0, 180, -462, 0, -1150, 0, -540, 0, 930,
   0, -1102, -726, 0, -70, 210, 0, -779, 2100, 0, 490, 1218, 0, 0, -630, -990, 1178, 0, 0, 770,
   -1350, 0, -1260, 900, 0, -540, -1302, 0, -518, 0, 0, 0, 462, 729, 1450, 0, 0, 612, 0, 0, -1190,
   -78, 1620, 962, -390, 0, 0, -1020, 0, -220, -1110]
def L9 : List Int :=
  [1, -9, 27, -12, -90, 135, 54, -99, -189, -85, 657, -162, -135, -171, -810, 702, 495, 837, -673,
   -900, 243, -1053, -297, 1566, 2700, -1764, 81, -1188, -1377, 270, -2043, 3321, -756, 3726,
   3015, -4563, -3348, 504, -351, -1350, -468, -891, 7074, 1611, 2700, -2423, -1512, -3267, -5265,
   -1800, 3510, 2970, -6741, 8910, -1620, 7227, 7506, -648, -13923, -9045, 7884, -5985, -2079,
   -815, 6930, 1107, -1485, 12231, 5049, -8100, 15075, -11205, -4104, -10719, -18900, 7371, 5310,
   7587, -756, 6390, -11799, 16632, 4041, 13500, 1020, -9117, -297, -23274, -12078, 9180, -4212,
   -16236, 5535, 9855, 29700, -3780, -2862, -11034, 23463, 13500, -20322, 12177, 6318, -23751,
   -13230, -37206, -7794, 12393, 19619, 18900, -20223, 21303, 3690, 12933, -11880, 36630, -18171,
   7992, 6327, -29700, -2565, -135, -14472, -43848, 19800, -24516, -10044, 18963, 44172, 31590,
   2520, -3861, 15282, -32652, -11475, 46799, 22995, -34614, -8424, -26730, 21087, -38664, -53424,
   9018, -37800, 44577, 48573, 7425, -34101, 27000, 31266, 35442, 17874, 3996, -53820, 15228,
   -32643, 19305, 6210, -18090, -22815, -20817, 39096, -81819, -43470, 8076, 9828, -2376, 74034,
   47700, 65826, -45900, 29232, -17604, -13500, 37746, -39636, -6156, 37269, -3780, -86184, 10971,
   -29511, -9477, 33165, -118719, 57348, -18909, -37044, 70740, 909, 72981, -46413, 83412, 24300,
   53082, 28611, 16767, -80879, -61200]
def L12 : List Int :=
  [1, -12, 54, -88, -99, 540, -418, -648, 594, 836, 1056, -4104, -209, 4104, -594, 4256, -6480,
   -4752, -298, 5016, 17226, -12100, -5346, -1296, -9063, -7128, 19494, 29160, -10032, -7668,
   -34738, 8712, -22572, 21812, 49248, -46872, 67562, 2508, -47520, -76912, -25191, 67716, 32076,
   7128, 29754, 36784, -51072, 45144, -122398, -53460, 11286, -27256, 57024, 122364, 99902, 3576,
   -29646, -221616, 41382, -52272, 130549, -206712, -180036, 336512, 145200, 100980, -73568,
   221616, -317142, -148324, 15552, -225720, -32076, 108756, 196614, 74360, -58806, 229824,
   120878, -233928, 361152, -111340, -349920, -491832, -196569, -82764, 707454, 18392, 92016,
   493668, -559450, 416856, -16092, 320760, -361152, -724032, 7106, 270864, -530442, 56168,
   -261744, 52272, 930204, 406296, 451440, -339196, 562464, -653400, -374528, -810744, -248292,
   779360, 20691, -744876, -272746, 570240, -153846, -69984, 922944, 1154736, 657074, -694980,
   -489402, -349448, -812592, 1341900, -2216160, -384912, 132354, 26224, 58806, 943272, 1052676,
   -357048, 967518, -518320, -441408, -112860, 2222726, -421344, -196614, -1552276, -541728,
   -1515888, -1067021, 1468776, -1072170, -414072, 2216160, 1715472, 1064800, -135432, -1875852,
   1585892, 327072, -730728, 584858, 470448, -2482866, -320760, -1468368, 496584, 87362, -1198824,
   114048, 377948, 29502, 1177848, 639122, 355752, 2298240, 2276560, 2659392, -2904660, -3991570,
   -1715472, 1429218, -2531088, 627264, 1161864, -1777203, -1566588, 3648348, -1089232, -1705374,
   -1715472, 3505766, 2160432, 248292, 4043852, -4038144, 5187456, -2566080, 1197900, -950346,
   -2437776, -1211760, -4153248, -520738, 882816]
def L15 : List Int :=
  [1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990,
   -9750, 34020, 43015, -46605, -13860, -127385, 106485, 165240, -79275, -16380, -92340, -35840,
   -151995, 188550, 315783, 90090, -271215, -307485, 20475, -505440, 915385, 209340, -284130,
   337645, -294225, 269325, -1707970, -70305, 1297620, 574210, 492765, 251370, -847245, -1102725,
   438129, -1416190, 641445, 0, 1537330, 1239420, -800370, 1403815, -472080, -2750895, -2707950,
   -761490, 952560, 7162255, -1869450, -1047150, 1169350, 728805, 500175, -5564055, 1575990,
   -5375160, 939590, 1736280, 4629870, 151789, 2775045, 8922960, -9469990, -4736745, -408240,
   -2820545, -7843095, 4410630, 7312455, 4813590, -2678940, -1306095, 4328205, 4383720, 2850575,
   650415, -16312140, -13250360, 3613365, -10234350, 25950965, -2986830, -126360, 14627375,
   -1348440, 4511430, -1500905, -9198165, -15036840, -6051657, 1866045, 14079420, -25952080,
   8872605, 13162500, 3784270, -3698940, 21802365, 13822370, 2059575, -5443200, -36745585,
   4354350, -32495760, -2579090, -10418370, 35281575, 23239370, 2164095, 6259680, -36269395,
   27197715, 39008880, 4624130, -24190320, -46725255, 21403445, -9364305, -49460220, 27860480,
   -14923755, 10128510, 3267385, 9231495, 4416930, 84066950, 24607620, -24426360, -20576010,
   -22731630, -33827220, -55611745, 37965930, -25008750, 6789020, -6995835, 46937880, -32399325,
   19526415, 21899880, 10264600, -7542990, 62460720, 53250665, -55884570, 49246380, -109977255,
   -58941300, -17829630, -48743275, 26869050, 47617605, -63874780, 60856560, 34399080, 63857745,
   -6648915, -29717010, 127947820, 85312500, -119541825, -135014845, -24014445, -39905460,
   84706867, 1467375, 6761430, -81434260, -59929440, -25446960, 106918315, -47015700, 20650140,
   193630840, -2268825, 34783740, 127085210, -10985415, -141015195, -172260130, 50869995,
   -39040380, -86690270, -21624225]
def L18 : List Int :=
  [1, -18, 135, -510, 765, 1242, -7038, 8280, 9180, -27710, 3519, 20196, 50370, -68850, -153765,
   244782, 52785, -71010, -130525, -343620, 517293, 54978, 498780, -390150, -1835865, 1161270,
   896751, 793730, -633420, -906660, -75582, -2589984, 1523745, 3589380, 2472615, -3740850,
   -767039, -4649670, -4222800, 11166210, 1718937, 4728294, -10403235, 2349450, 5331285,
   -23826622, 6799950, 7601040, 14132100, 7375230, -989604, -16889958, -19556595, -1794690,
   6516610, 16045416, -10484343, 48988800, -10299960, -31037580, 6486723, -21198150, -924885,
   -25688700, -14287140, 52029486, 86795778, 45900, -17620875, -112599720, 9017955, 1360476,
   -46670270, 78420150, -34415820, 65991042, 38393973, 75746610, -124838820, 7422030, 38533050,
   -156118718, -71136585, -26920350, 236345730, -89959716, 90024723, 195022980, 36215100,
   -156734730, -153057119, -131160492, -200991780, 265786500, 162542475, -101009376, -47854881,
   62559540, 175246200, 277603200, -229438800, 107153550, -386441790, -263819430, 77479065,
   -274645404, 428879196, -6726780, -28038780, 450951570, 526572603, -454098558, -10203570,
   -254377800, -354504060, -227791908, -163327347, 435317570, -99851625, -34055640, 450696960,
   214020054, -391928625, 936291150, -555307515, 310659138, -47886621, -117298980, -592247700,
   -1767636030, 197489799, 417063600, 2091050235, -457343010, -103550265, 627094402, 73087353,
   42058170, -404802300, -97511490, -307155915, -947934738, -534880485, -162112050, -29675710,
   1507438350, 427716855, -1124840190, 462396600, 1694862090, -717823215, 1141253640, -559631160,
   38546820, -90569745, -1562324004, -2082024000, -1221691230, 1320891840, 965664990, -495870687,
   1402782030, 3004646400, -777109950, 1556365725, -1395752700, 68282676, -3216593970, 918634950,
   840064860, -2118398049, 1694468098, -2156609835, -1261033650, 521423490, 607203450,
   -1187838756, 4672888380, 1907833500, 1588257180, -1621478462, -2021892246, 177252030,
   391189890, 683087625, 715330710, -7034667507, -2943241740, 2371331700, -3380227200, 2810136924,
   4260828150, 5277887490, -1080747000, -57820230, -386935164, 5164257789, -4254223140,
   -5694767100, 1017272520]
def L21 : List Int :=
  [1, -21, 189, -910, 2205, -378, -13321, 33345, -10395, -86870, 122703, 46683, -98287, -264915,
   96390, 1163064, -1113588, -1066527, 1042055, 536025, 2287467, -3603805, -1391733, 478170,
   -562555, 13742379, -7889805, -12745348, -1009470, 6926850, 21064883, -13691664, 4004343,
   -8355270, -30343950, 5444712, 39441969, 30902949, -22027005, 4899895, -91000161, -20752011,
   44496424, 116926740, 78003135, -226108554, 116695530, -60695838, -129044790, 45585540,
   12284811, 283682483, -27484758, 67323690, -214802315, -371932239, -82198368, 417708354,
   111666555, -52005240, 638583673, -444188745, -237602295, -567970480, 43637055, 576707796,
   -400022259, 341089497, 280802025, 408518215, 605957193, -681119145, -2097510107, 178523415,
   -114017085, 1294459054, 1259851698, -395936100, 825849885, -755830845, 224243019, -2566400585,
   -408874242, 693647955, 1174425490, -1533234843, 944315253, 4929083341, -2896680150, 837058320,
   -1662770753, -86999157, -2907571275, -1054415530, 154033110, -2631729177, 6834150050,
   6506694684, 2406336660, -8531638360, -2570420601, 835371117, -3776824261, 17334135, 3005512965,
   -3962727241, 3394367613, 1674066366, 1831163915, 9675444975, -4638505851, -470511573,
   -7226945334, -1984753260, -2886200205, -3277380015, -3542499576, 7108862460, 516036885,
   8749762560, 23073233701, -16559671275, -589467375, -621266030, -14047912620, -9873411597,
   -1427454266, 41809152, 8161994295, -5627832490, 32452074459, 5330325609, -27912318161,
   7008613290, -692506395, 29194385640, -15388495122, -6044259312, -40948031355, -4846020795,
   782992413, 3488503837, 38782369080, -2374229340, 28112471345, -2193913827, 1362238290,
   -22520473725, 19269433575, -8338442805, -47369561498, -34643853657, 6453091827, 40618530260,
   -5640802440, -8035613397, 56220671689, 15962029461, 2931333300, 4954343240, -77548244697,
   47249624646, 14285399303, -28276810590, -25942543515, -32222834784, -8452228806, 3284996904,
   -1702831760, 34747323975, -6667081785, 74023864530, 63865865175, -25483545675, 26371696855,
   -20051999730, -50065696107, -167281182950, 28424333700, -15641447220, 29252762917, 42620901498,
   73792687122, -37805736290, -27726712020, 90471133872, -64303207234, 166324013037, 13901410215,
   -77213528210, -76482050925, -55529640369, -43712869767, -37250101350, -19983071115,
   194978031542, -120168877725, -114149698740, 100457800555, 20825668500]

/-- τ(1), ..., τ(200) (index i holds τ(i+1)), i.e. `Π (1-q^n)^24`. -/
def tauTable : List Int :=
  [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738,
   401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109760, -4219488, -12830688, 18643272,
   21288960, -25499225, 13865712, -73279080, 24647168, 128406630, -29211840, -52843168,
   -196706304, 134722224, 165742416, -80873520, 167282496, -182213314, -255874080, -145589976,
   408038400, 308120442, 101267712, -17125708, -786948864, -548895690, -447438528, 2687348496,
   248758272, -1696965207, 611981400, -1740295368, 850430336, -1596055698, 1758697920, 2582175960,
   -1414533120, 2686677840, -3081759120, -5189203740, -1791659520, 6956478662, 1268236032,
   1902838392, 2699296768, -2790474540, -3233333376, -15481826884, 10165534848, 4698104544,
   1940964480, 9791485272, -9600560640, 1463791322, 4373119536, -6425804700, -15693610240,
   -8951543328, 3494159424, 38116845680, 4767866880, 1665188361, -7394890608, -29335099668,
   6211086336, -33355661220, 411016992, 32358470760, 45164021760, -24992917110, 13173496560,
   9673645072, -27442896384, -13316478336, -64496363904, 51494658600, -49569988608, 75013568546,
   40727164968, -60754911516, 37534859200, 81742959102, 41767088832, -225755128648, -48807306240,
   -20380127040, 38305336752, 90241258356, 107866805760, 73482676310, -61972223040, -45917755128,
   -16528605184, -85146862638, -64480268160, 90047003760, -189014559360, 65655879534,
   124540889760, 115632958896, 102825676800, 498319933, -166955487888, 77646351384, 77785143296,
   -359001100500, -45668121408, -262717201024, 338071388160, -4315678416, 66971388960,
   631528759932, -198311113728, -178514816480, 371563845216, -353937956400, -583413304320,
   -297198746214, -112754509056, 596793577940, 119045821440, 677211820992, -234995646528,
   -308865667656, -112181096448, 620204022900, -35130991728, -427635232164, 268217998208,
   -1115433620850, 154219312800, -824447297848, 900676761600, 784811057562, 214837039872,
   -255232501440, 214308444672, 1315116754406, -914804296320, -402206035896, -950091448320,
   -312162946368, -39964520664, -357832759588, -453553290624, 650708341920, 704042392032,
   2754833892216, -356462346240, -1458379197393, 800535869280, -1211595753060, 25209042176,
   -950387449578, -776603298240, 426959023400, 527734751232, -1307679342480, 599830010640,
   1681384224780, 807974455680, -996774496018, -232167481728, 1753032622824, 1574983618560,
   -880090306620, 319595480064, -3691995187608, -3955776986112, 1226984915520, -1235871806400,
   2762403350592, 680222785536, 5442387685442, -1800325645104, -703199584080, 2497932784704,
   -2876091504354, 1458117876384, 728391402200, -2154174528000]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem e3_eq : e3 = L3 := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem step6 : pmulN 200 L3 L3 = L6 := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem step9 : pmulN 200 L3 L6 = L9 := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem step12 : pmulN 200 L3 L9 = L12 := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem step15 : pmulN 200 L3 L12 = L15 := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem step18 : pmulN 200 L3 L15 = L18 := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem step21 : pmulN 200 L3 L18 = L21 := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem step24 : pmulN 200 L3 L21 = tauTable := by rfl

/-- **The table is the Int list product `(Π (1-q^n)^3)^8`.** -/
theorem deltaList_eq : delta24 = tauTable := by
  show pmulN 200 e3 (pmulN 200 e3 (pmulN 200 e3 (pmulN 200 e3 (pmulN 200 e3
    (pmulN 200 e3 (pmulN 200 e3 e3)))))) = tauTable
  rw [e3_eq, step6, step9, step12, step15, step18, step21, step24]

/-- `τ(n)` for `1 ≤ n ≤ 200`. -/
def tau (n : Nat) : Int := ESChain.nth tauTable (n - 1)

theorem tau_values : tau 1 = 1 ∧ tau 2 = -24 ∧ tau 3 = 252 ∧ tau 4 = -1472 ∧ tau 6 = -6048 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Boolean checks (comparisons written by hand) -/

def intEq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => false
  | Int.negSucc a, Int.negSucc b => Nat.beq a b

def intLe (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

/-- gcd with fuel. -/
def gcdF : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | f + 1, a, b => match Nat.beq b 0 with
    | true => a
    | false => gcdF f b (a % b)

/-- `P 1 && ... && P k`. -/
def allTo (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => allTo P k && P (k + 1)

/-- For all `m, n ≥ 1` with `mn ≤ 200` and `gcd(m,n) = 1`: `f(mn) = f(m) f(n)`.
    (For each m, n runs over `1, ..., 200 / m`, which are exactly the n with mn ≤ 200.) -/
def multCheck (f : Nat → Int) : Bool :=
  allTo (fun m => allTo (fun n =>
    !(Nat.beq (gcdF 200 m n) 1) || intEq (f (m * n)) (f m * f n)) (200 / m)) 200

/-- For all `r ≥ 1` with `p^(r+1) ≤ 200`:
    `f(p^(r+1)) = f(p) f(p^r) - c(p) f(p^(r-1))`. -/
def heckeCheckP (f : Nat → Int) (c : Nat → Int) (p : Nat) : Bool :=
  allTo (fun r => !(Nat.ble (p ^ (r + 1)) 200) ||
    intEq (f (p ^ (r + 1))) (f p * f (p ^ r) - c p * f (p ^ (r - 1)))) 7

def heckeCheck (f : Nat → Int) (c : Nat → Int) : Bool :=
  ESChain.primes200.all (heckeCheckP f c)

/-- For every prime `p < 200`: `f(p)^2 ≤ 4 c(p)`. -/
def ramCheck (f : Nat → Int) (c : Nat → Int) : Bool :=
  ESChain.primes200.all (fun p => intLe (f p * f p) (4 * c p))

/-- Weight 12: `p^11`. -/
def c12 (p : Nat) : Int := Int.ofNat (p ^ 11)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- **τ(mn) = τ(m) τ(n)** for all coprime m, n with mn ≤ 200. -/
theorem tau_mult : multCheck tau = true := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- **τ(p^(r+1)) = τ(p) τ(p^r) - p^11 τ(p^(r-1))** for all p^(r+1) ≤ 200, r ≥ 1. -/
theorem tau_hecke : heckeCheck tau c12 = true := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- **τ(p)^2 ≤ 4 p^11** for every prime p < 200. -/
theorem tau_ramanujan : ramCheck tau c12 = true := by rfl

/-! ## 11a, weight 2 -/

/-- Coefficients of q^1, ..., q^200 of `q Π (1-q^n)^2 (1-q^(11n))^2`. -/
def a11Table : List Int :=
  [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, -2, 4, 4, -1, -4, -2, 4, 0, 2, 2, -2, -1, 0, -4, -8, 5,
   -4, 0, 2, 7, 8, -1, 4, -2, -4, 3, 0, -4, 0, -8, -4, -6, 2, -2, 2, 8, 4, -3, 8, 2, 8, -6, -10,
   1, 0, 0, 0, 5, -2, 12, -14, 4, -8, 4, 2, -7, -4, 1, 4, -3, 0, 4, -6, 4, 0, -2, 8, -10, -4, 1,
   16, -6, 4, -2, 12, 0, 0, 15, 4, -8, -2, -7, -16, 0, -8, -7, 6, -2, -8, 2, -4, -16, 0, 2, 12,
   18, 10, 10, -2, -3, 8, 9, 0, -1, 0, -8, -10, 4, 0, 1, -24, 8, 14, -9, -8, 8, 0, 6, -8, -18, -2,
   0, 14, 5, 0, -7, -2, 10, -4, -8, 6, 4, 8, 0, -8, 3, 6, -10, -8, 2, 0, 4, 4, 7, -8, -7, 20, 6,
   8, 2, -2, 4, -16, -1, 12, -12, 0, 3, 4, 0, -12, -6, 0, 8, -4, -5, -30, -15, -4, 7, 16, -12, 0,
   3, 14, -2, 16, -10, 0, 17, 8, 4, 14, -4, -6, -2, 4, 0, 0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem a11List_eq : ESChain.etaProd 200 = a11Table := by rfl

def a11 (n : Nat) : Int := ESChain.nth a11Table (n - 1)

theorem a11_values : a11 2 = -2 ∧ a11 3 = -1 ∧ a11 5 = 1 ∧ a11 11 = 1 := ⟨rfl, rfl, rfl, rfl⟩

/-- Weight 2, level 11: `χ(p) p` with the trivial character mod 11, so `χ(11) = 0`. -/
def c2 (p : Nat) : Int := match Nat.beq p 11 with
  | true => 0
  | false => Int.ofNat p

/-- The bound `4p`, for every p. -/
def c2b (p : Nat) : Int := Int.ofNat p

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- `a(mn) = a(m) a(n)` for all coprime m, n with mn ≤ 200. -/
theorem a11_mult : multCheck a11 = true := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- `a(p^(r+1)) = a_p a(p^r) - p a(p^(r-1))` for p ≠ 11, and `a(11^(r+1)) = a_11 a(11^r)`. -/
theorem a11_hecke : heckeCheck a11 c2 = true := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- `a_p^2 ≤ 4p` for every prime p < 200. -/
theorem a11_ramanujan : ramCheck a11 c2b = true := by rfl

end HeckeChain

#print axioms HeckeChain.add_zero'
#print axioms HeckeChain.one_mul'
#print axioms HeckeChain.right_distrib'
#print axioms HeckeChain.sumR_ext
#print axioms HeckeChain.sumR_shift
#print axioms HeckeChain.mul_sumR
#print axioms HeckeChain.s_succ
#print axioms HeckeChain.hecke_rec
#print axioms HeckeChain.hecke_rec_nat
#print axioms HeckeChain.s_nat_values
#print axioms HeckeChain.e3_eq
#print axioms HeckeChain.step6
#print axioms HeckeChain.step9
#print axioms HeckeChain.step12
#print axioms HeckeChain.step15
#print axioms HeckeChain.step18
#print axioms HeckeChain.step21
#print axioms HeckeChain.step24
#print axioms HeckeChain.deltaList_eq
#print axioms HeckeChain.tau_values
#print axioms HeckeChain.tau_mult
#print axioms HeckeChain.tau_hecke
#print axioms HeckeChain.tau_ramanujan
#print axioms HeckeChain.a11List_eq
#print axioms HeckeChain.a11_values
#print axioms HeckeChain.a11_mult
#print axioms HeckeChain.a11_hecke
#print axioms HeckeChain.a11_ramanujan
