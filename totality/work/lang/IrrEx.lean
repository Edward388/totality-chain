/-
  lang/IrrEx — every monic f of positive degree has a monic irreducible factor modulo ℓ = m + 2, and so every number
  field has a place over every prime ℓ at which F.f is squarefree (tool E1 of P1e').
  The proof is a finite search. Coefficients are reduced into [0, ℓ) (redI); a monic factor a of f mod ℓ can be
  replaced by its reduction polyV v (v a list of residues), so "f has a factorization mod ℓ into monic factors of
  positive degree" is decided by searching all pairs (v, w) of residue lists of length 1 … deg f (anyD over lensT).
  If a pair is found, recurse on the smaller factor (deg_rel); if not, f itself is irreducible mod ℓ.
    redI, redI_lt, redI_spec          c ≡ redI c (mod ℓ), 0 ≤ redI c < ℓ
    dvd_of_red, red_of_dvd, dvdD      ℓ | x decided by redI x = 0
    allLt, peqD, anyD                 bounded ∀, f ≡ g (mod ℓ), ∃ in a list: decidable
    rng, consAll, ext, tuples, lensT  the residue lists; mem_tuples, mem_lensT
    polyV, mkV, red_cong              the monic polynomial with low coefficients v; polyV (reduced a) ≡ a
    pm_trans, pm_mul2, dvd_mul        congruences of products
    not_unit, deg_rel                 a b ≡ f (all monic) ⇒ deg a + deg b = deg f
    irr_ex                            ∃ g, IrrMod ℓ g ∧ DvdMod ℓ g f
    place_ex                          SqfreeMod ℓ F.f ⇒ ∃ a place P of F with P.p = ℓ
  Lean 4 core plus lang/CompY1, lang/ZMod, lang/ZPRed2; proofs by hand, no axioms.
-/
import lang.CompY1
import lang.ZMod
import lang.ZPRed2

namespace IrrEx

open NumField ZPDeg ZPDeg2 ZPMod

section red
variable (m : Nat)

/-- the residue of c in [0, ℓ), ℓ = m + 2. -/
def redI : Int → Nat
  | Int.ofNat n => ZMod.md (m + 1) n
  | Int.negSucc n => ZMod.md (m + 1) ((m + 1) * (n + 1))

theorem redI_lt : ∀ c, redI m c < m + 1 + 1
  | Int.ofNat n => ZMod.md_lt (m + 1) n
  | Int.negSucc n => ZMod.md_lt (m + 1) ((m + 1) * (n + 1))

theorem sub_nat (n r q : Nat) (h : n = r + q * (m + 1 + 1)) :
    Int.ofNat n - Int.ofNat r = Int.ofNat (m + 1 + 1) * Int.ofNat q := by
  rw [h]
  show Int.ofNat r + Int.ofNat q * (Int.ofNat m + 1 + 1) - Int.ofNat r = (Int.ofNat m + 1 + 1) * Int.ofNat q
  lib_int

theorem negS : ∀ n : Nat, Int.negSucc n = -Int.ofNat n - 1
  | 0 => rfl
  | _ + 1 => rfl

/-- c − redI c is a multiple of ℓ. -/
theorem redI_spec : ∀ c : Int, Exists fun t : Int => c - Int.ofNat (redI m c) = Int.ofNat (m + 1 + 1) * t
  | Int.ofNat n => match ZMod.md_spec (m + 1) n with
    | ⟨q, hq⟩ => ⟨Int.ofNat q, sub_nat m n _ q hq⟩
  | Int.negSucc n => match ZMod.md_spec (m + 1) ((m + 1) * (n + 1)) with
    | ⟨q, hq⟩ =>
      have e : Int.ofNat ((m + 1) * (n + 1)) - Int.ofNat (ZMod.md (m + 1) ((m + 1) * (n + 1)))
          = Int.ofNat (m + 1 + 1) * Int.ofNat q := sub_nat m _ _ q hq
      have e2 : Int.ofNat (ZMod.md (m + 1) ((m + 1) * (n + 1)))
          = Int.ofNat ((m + 1) * (n + 1)) - Int.ofNat (m + 1 + 1) * Int.ofNat q := by
        rw [← e]
        lib_int
      ⟨Int.ofNat q - Int.ofNat (n + 1), by
        show Int.negSucc n - Int.ofNat (ZMod.md (m + 1) ((m + 1) * (n + 1))) = _
        rw [negS, e2]
        show -Int.ofNat n - 1 - ((Int.ofNat m + 1) * (Int.ofNat n + 1) - (Int.ofNat m + 1 + 1) * Int.ofNat q)
          = (Int.ofNat m + 1 + 1) * (Int.ofNat q - (Int.ofNat n + 1))
        lib_int⟩

theorem dvd_of_red (x : Int) (h : redI m x = 0) : Exists fun t : Int => x = Int.ofNat (m + 1 + 1) * t :=
  match redI_spec m x with
  | ⟨t, ht⟩ => ⟨t, by
      rw [h] at ht
      exact (by lib_int : x = x - 0).trans ht⟩

theorem md0 (k : Nat) : ZMod.md (m + 1) (k * (m + 1 + 1)) = 0 :=
  (congrArg (ZMod.md (m + 1)) (by lib_nat : k * (m + 1 + 1) = 0 + k * (m + 1 + 1))).trans
    (ZMod.md_add_mul (m + 1) 0 k)

theorem red_of_dvd : ∀ (x t : Int), x = Int.ofNat (m + 1 + 1) * t → redI m x = 0
  | Int.ofNat n, Int.ofNat k, h => by
    have hn : n = (m + 1 + 1) * k := Int.ofNat.inj (show Int.ofNat n = Int.ofNat ((m + 1 + 1) * k) from h)
    show ZMod.md (m + 1) n = 0
    rw [hn, (by lib_nat : (m + 1 + 1) * k = k * (m + 1 + 1))]
    exact md0 m k
  | Int.ofNat n, Int.negSucc k, h =>
    Int.noConfusion (show Int.ofNat n = Int.negSucc ((m + 1 + 1) * k + (m + 1)) from h)
  | Int.negSucc n, Int.ofNat k, h =>
    Int.noConfusion (show Int.negSucc n = Int.ofNat ((m + 1 + 1) * k) from h)
  | Int.negSucc n, Int.negSucc k, h => by
    have hn : n = (m + 1 + 1) * k + (m + 1) :=
      Int.negSucc.inj (show Int.negSucc n = Int.negSucc ((m + 1 + 1) * k + (m + 1)) from h)
    show ZMod.md (m + 1) ((m + 1) * (n + 1)) = 0
    rw [hn, (by lib_nat : (m + 1) * ((m + 1 + 1) * k + (m + 1) + 1) = ((m + 1) * (k + 1)) * (m + 1 + 1))]
    exact md0 m _

/-- ℓ | x is decidable. -/
def dvdD (x : Int) : Decidable (Exists fun t : Int => x = Int.ofNat (m + 1 + 1) * t) :=
  match Nat.decEq (redI m x) 0 with
  | isTrue h => isTrue (dvd_of_red m x h)
  | isFalse h => isFalse (fun e => match e with | ⟨t, ht⟩ => h (red_of_dvd m x t ht))

/-- 1 is not a multiple of ℓ. -/
theorem not_unit : ∀ t : Int, (1 : Int) = Int.ofNat (m + 1 + 1) * t → False
  | Int.ofNat 0, h => Nat.noConfusion (Int.ofNat.inj (show Int.ofNat 1 = Int.ofNat 0 from h))
  | Int.ofNat (k + 1), h => Nat.noConfusion (Nat.succ.inj (Int.ofNat.inj
      (show Int.ofNat (Nat.succ 0) = Int.ofNat (Nat.succ (Nat.succ ((m + 1 + 1) * k + m))) from h)))
  | Int.negSucc k, h => Int.noConfusion (show Int.ofNat 1 = Int.negSucc ((m + 1 + 1) * k + (m + 1)) from h)

/-- −1 is not a multiple of ℓ. -/
theorem not_unit' : ∀ t : Int, (-1 : Int) = Int.ofNat (m + 1 + 1) * t → False
  | Int.ofNat k, h => Int.noConfusion (show Int.negSucc 0 = Int.ofNat ((m + 1 + 1) * k) from h)
  | Int.negSucc k, h => Nat.noConfusion (Int.negSucc.inj
      (show Int.negSucc 0 = Int.negSucc (Nat.succ ((m + 1 + 1) * k + m)) from h))

end red

/-- a bounded ∀ is decidable. -/
def allLt (P : Nat → Prop) (d : ∀ i, Decidable (P i)) : ∀ K : Nat, Decidable (∀ i, i < K → P i)
  | 0 => isTrue (fun i h => absurd h (Nat.not_lt_zero i))
  | K + 1 => match allLt P d K, d K with
    | isTrue h1, isTrue h2 => isTrue (fun i hi => match Nat.lt_or_ge i K with
        | Or.inl l => h1 i l
        | Or.inr g => by
          rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) g]
          exact h2)
    | isFalse h1, _ => isFalse (fun h => h1 (fun i hi => h i (Nat.lt_succ_of_lt hi)))
    | isTrue _, isFalse h2 => isFalse (fun h => h2 (h K (Nat.lt_succ_self K)))

theorem cf_far (p q : ZP) (i : Nat) (h : p.length + q.length ≤ i) : cf p i = 0 ∧ cf q i = 0 :=
  match ZPRed2.le_ex h with
  | ⟨j, hj⟩ =>
    ⟨by rw [hj, (by lib_nat : j + (p.length + q.length) = (j + q.length) + p.length)]; exact cf_len p _,
     by rw [hj, (by lib_nat : j + (p.length + q.length) = (j + p.length) + q.length)]; exact cf_len q _⟩

/-- p ≡ q (mod ℓ) is decidable. -/
def peqD (m : Nat) (p q : ZP) : Decidable (PEqMod (Int.ofNat (m + 1 + 1)) p q) :=
  match allLt (fun i => Exists fun k : Int => cf p i - cf q i = Int.ofNat (m + 1 + 1) * k)
      (fun i => dvdD m (cf p i - cf q i)) (p.length + q.length) with
  | isTrue h => isTrue (fun i => match Nat.lt_or_ge i (p.length + q.length) with
      | Or.inl l => h i l
      | Or.inr g => ⟨0, by
          rw [(cf_far p q i g).1, (cf_far p q i g).2]
          lib_int⟩)
  | isFalse h => isFalse (fun H => h (fun i _ => H i))

/-- ∃ in a list is decidable. -/
def anyD {α : Type} (P : α → Prop) (d : ∀ x, Decidable (P x)) :
    ∀ l : List α, Decidable (Exists fun x => x ∈ l ∧ P x)
  | [] => isFalse (fun e => match e with | ⟨_, hx, _⟩ => nomatch hx)
  | a :: l => match d a, anyD P d l with
    | isTrue h, _ => isTrue ⟨a, List.Mem.head _, h⟩
    | isFalse _, isTrue h => isTrue (match h with | ⟨x, hx, hp⟩ => ⟨x, List.Mem.tail _ hx, hp⟩)
    | isFalse h1, isFalse h2 => isFalse (fun e => match e with
      | ⟨x, hx, hp⟩ => by
        cases hx with
        | head => exact h1 hp
        | tail _ hx' => exact h2 ⟨x, hx', hp⟩)

/-- [b − 1, …, 1, 0]. -/
def rng : Nat → List Nat
  | 0 => []
  | b + 1 => b :: rng b

theorem mem_rng : ∀ (b x : Nat), x < b → x ∈ rng b
  | 0, x, h => absurd h (Nat.not_lt_zero x)
  | b + 1, x, h => match Nat.lt_or_ge x b with
    | Or.inl l => List.Mem.tail _ (mem_rng b x l)
    | Or.inr g => by
      rw [Nat.le_antisymm (Nat.le_of_lt_succ h) g]
      exact List.Mem.head _

def consAll (x : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | t :: ts => (x :: t) :: consAll x ts

theorem mem_consAll (x : Nat) (t : List Nat) : ∀ ts : List (List Nat), t ∈ ts → (x :: t) ∈ consAll x ts
  | [], h => nomatch h
  | _ :: ts, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_consAll x t ts h')

theorem mem_app_l {α : Type} (x : α) (l2 : List α) : ∀ l1 : List α, x ∈ l1 → x ∈ l1 ++ l2
  | [], h => nomatch h
  | _ :: l1, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_app_l x l2 l1 h')

theorem mem_app_r {α : Type} (x : α) (l2 : List α) (h : x ∈ l2) : ∀ l1 : List α, x ∈ l1 ++ l2
  | [] => h
  | _ :: l1 => List.Mem.tail _ (mem_app_r x l2 h l1)

def ext : List Nat → List (List Nat) → List (List Nat)
  | [], _ => []
  | x :: xs, ts => consAll x ts ++ ext xs ts

theorem mem_ext (t : List Nat) (ts : List (List Nat)) (ht : t ∈ ts) :
    ∀ (xs : List Nat) (x : Nat), x ∈ xs → (x :: t) ∈ ext xs ts
  | [], _, h => nomatch h
  | y :: xs, x, h => by
    cases h with
    | head => exact mem_app_l _ _ _ (mem_consAll _ t ts ht)
    | tail _ h' => exact mem_app_r _ _ (mem_ext t ts ht xs x h') _

/-- all lists of length D with entries < b. -/
def tuples (b : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | D + 1 => ext (rng b) (tuples b D)

theorem mem_tuples (b : Nat) : ∀ v : List Nat, (∀ x, x ∈ v → x < b) → v ∈ tuples b v.length
  | [], _ => List.Mem.head _
  | x :: v, h => mem_ext v (tuples b v.length) (mem_tuples b v (fun y hy => h y (List.Mem.tail _ hy))) (rng b) x
      (mem_rng b x (h x (List.Mem.head _)))

/-- all lists of length 1 … K with entries < b. -/
def lensT (b : Nat) : Nat → List (List Nat)
  | 0 => []
  | K + 1 => tuples b (K + 1) ++ lensT b K

theorem mem_lensT (b : Nat) (v : List Nat) (hv : ∀ x, x ∈ v → x < b) (k : Nat) (hk : v.length = k + 1) :
    ∀ K, k + 1 ≤ K → v ∈ lensT b K
  | 0, h => absurd h (Nat.not_succ_le_zero k)
  | K + 1, h => match Nat.lt_or_ge k K with
    | Or.inl l => mem_app_r _ _ (mem_lensT b v hv k hk K l) _
    | Or.inr g => by
      have e : v.length = K + 1 := by rw [hk, Nat.le_antisymm (Nat.le_of_succ_le_succ h) g]
      have hm := mem_tuples b v hv
      rw [e] at hm
      exact mem_app_l _ _ _ hm

/-- v₀ + v₁ y + … + y^|v|. -/
def polyV : List Nat → ZP
  | [] => [1]
  | x :: v => Int.ofNat x :: polyV v

theorem top_polyV : ∀ v : List Nat, cf (polyV v) v.length = 1 ∧ VanAbove (polyV v) v.length
  | [] => ⟨rfl, fun i => cf_nil i⟩
  | _ :: v => ⟨(top_polyV v).1, fun i => (top_polyV v).2 i⟩

theorem monic_polyV (v : List Nat) : Monic (polyV v) :=
  CompY1.monic_of_top _ _ (top_polyV v).2 (top_polyV v).1

theorem deg_polyV (v : List Nat) : degZ (polyV v) = v.length :=
  deg_of_top _ _ (top_polyV v).2 (by rw [(top_polyV v).1]; exact fun e => zero_ne_one' e.symm)

/-- [g 0, …, g (d − 1)]. -/
def mkV (g : Nat → Nat) : Nat → List Nat
  | 0 => []
  | d + 1 => g 0 :: mkV (fun i => g (i + 1)) d

theorem len_mkV : ∀ (g : Nat → Nat) (d : Nat), (mkV g d).length = d
  | _, 0 => rfl
  | g, d + 1 => congrArg Nat.succ (len_mkV (fun i => g (i + 1)) d)

theorem lt_mkV (b : Nat) : ∀ (g : Nat → Nat), (∀ i, g i < b) → ∀ (d x : Nat), x ∈ mkV g d → x < b
  | _, _, 0, _, h => nomatch h
  | g, hg, d + 1, x, h => by
    cases h with
    | head => exact hg 0
    | tail _ h' => exact lt_mkV b (fun i => g (i + 1)) (fun i => hg (i + 1)) d x h'

theorem cf_mkV : ∀ (g : Nat → Nat) (d i : Nat), i < d → cf (polyV (mkV g d)) i = Int.ofNat (g i)
  | _, 0, i, h => absurd h (Nat.not_lt_zero i)
  | _, _ + 1, 0, _ => rfl
  | g, d + 1, i + 1, h => cf_mkV (fun i => g (i + 1)) d i (Nat.le_of_succ_le_succ h)

/-- **the reduction of a monic a is congruent to a mod ℓ**. -/
theorem red_cong (m : Nat) (a : ZP) (ha : Monic a) :
    PEqMod (Int.ofNat (m + 1 + 1)) (polyV (mkV (fun i => redI m (cf a i)) (degZ a))) a := fun i =>
  have ta := monic_top a ha
  have tp := top_polyV (mkV (fun i => redI m (cf a i)) (degZ a))
  have hl := len_mkV (fun i => redI m (cf a i)) (degZ a)
  have hv : VanAbove (polyV (mkV (fun i => redI m (cf a i)) (degZ a))) (degZ a) := fun j =>
    (congrArg (fun n => cf (polyV (mkV (fun i => redI m (cf a i)) (degZ a))) (j + (n + 1))) hl).symm.trans (tp.2 j)
  have h1 : cf (polyV (mkV (fun i => redI m (cf a i)) (degZ a))) (degZ a) = 1 :=
    (congrArg (fun n => cf (polyV (mkV (fun i => redI m (cf a i)) (degZ a))) n) hl).symm.trans tp.1
  match tri i (degZ a) with
  | Or.inl e => ⟨0, by
      rw [e, h1, ta.2]
      lib_int⟩
  | Or.inr (Or.inl ⟨k, hk⟩) =>
    have hlt : i < degZ a := Nat.le.intro (show i + 1 + k = degZ a by rw [hk]; lib_nat)
    match redI_spec m (cf a i) with
    | ⟨t, ht⟩ => ⟨-t, by
        rw [cf_mkV _ _ i hlt]
        show Int.ofNat (redI m (cf a i)) - cf a i = Int.ofNat (m + 1 + 1) * -t
        rw [(by lib_int : Int.ofNat (redI m (cf a i)) - cf a i = -(cf a i - Int.ofNat (redI m (cf a i)))), ht]
        lib_int⟩
  | Or.inr (Or.inr ⟨k, hk⟩) => ⟨0, by
      rw [hk, hv k, ta.1 k]
      lib_int⟩

theorem pm_trans (M : Int) (p q r : ZP) (h1 : PEqMod M p q) (h2 : PEqMod M q r) : PEqMod M p r := fun i =>
  match h1 i, h2 i with
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, by
      rw [(by lib_int : cf p i - cf r i = (cf p i - cf q i) + (cf q i - cf r i)), ha, hb]
      lib_int⟩

theorem pm_mul_l (M : Int) (a b w : ZP) (h : PEqMod M a b) : PEqMod M (mulZ a w) (mulZ b w) :=
  fun k => peqmod_mul M w a b h k

theorem pm_mul_r (M : Int) (a b w : ZP) (h : PEqMod M a b) : PEqMod M (mulZ w a) (mulZ w b) := fun k =>
  match peqmod_mul M w a b h k with
  | ⟨t, ht⟩ => ⟨t, by rw [mul_comm_cf w a, mul_comm_cf w b]; exact ht⟩

theorem pm_mul2 (M : Int) (a a' b b' : ZP) (ha : PEqMod M a a') (hb : PEqMod M b b') :
    PEqMod M (mulZ a b) (mulZ a' b') :=
  pm_trans M _ _ _ (pm_mul_l M a a' b ha) (pm_mul_r M b b' a' hb)

/-- g q ≡ a and a b ≡ f give g (q b) ≡ f. -/
theorem dvd_mul (M : Int) (g q a b f : ZP) (hq : PEqMod M (mulZ g q) a) (h : PEqMod M (mulZ a b) f) :
    PEqMod M (mulZ g (mulZ q b)) f :=
  pm_trans M _ _ _ (fun i => ⟨0, by rw [mul_assoc_cf b g q i]; lib_int⟩) (pm_trans M _ _ _ (pm_mul_l M _ _ b hq) h)

theorem mul_one_r (f : ZP) (i : Nat) : cf (mulZ f [1]) i = cf f i := by
  rw [mul_comm_cf, cf_mul_cons]
  cases i with
  | zero =>
    show 1 * cf f 0 + 0 = cf f 0
    lib_int
  | succ i =>
    show 1 * cf f (i + 1) + cf [] i = cf f (i + 1)
    rw [cf_nil]
    lib_int

theorem dvd_self (L : Nat) (f : ZP) : DvdMod L f f :=
  ⟨[1], fun i => ⟨0, by rw [mul_one_r]; lib_int⟩⟩

/-- **a b ≡ f (mod ℓ), all monic ⇒ deg a + deg b = deg f**. -/
theorem deg_rel (m : Nat) (a b f : ZP) (ha : Monic a) (hb : Monic b) (hf : Monic f)
    (h : PEqMod (Int.ofNat (m + 1 + 1)) (mulZ a b) f) : degZ b + degZ a = degZ f :=
  have ta := monic_top a ha
  have tb := monic_top b hb
  have tf := monic_top f hf
  have tm := top_mul b (degZ b) tb.1 a (degZ a) ta.1
  match tri (degZ b + degZ a) (degZ f) with
  | Or.inl e => e
  | Or.inr (Or.inl ⟨k, hk⟩) =>
    match h (degZ f) with
    | ⟨t, ht⟩ => (not_unit' m t (by
        have z : cf (mulZ a b) (degZ f) = 0 := by rw [hk]; exact tm.1 k
        rw [z, tf.2] at ht
        exact (by lib_int : (-1 : Int) = 0 - 1).trans ht)).elim
  | Or.inr (Or.inr ⟨k, hk⟩) =>
    match h (degZ b + degZ a) with
    | ⟨t, ht⟩ => (not_unit m t (by
        have z : cf f (degZ b + degZ a) = 0 := by rw [hk]; exact tf.1 k
        rw [z, tm.2, ta.2, tb.2] at ht
        exact (by lib_int : (1 : Int) = 1 * 1 - 0).trans ht)).elim

def NonNil : List Nat → Prop
  | [] => False
  | _ :: _ => True

def nnD : ∀ v : List Nat, Decidable (NonNil v)
  | [] => isFalse (fun h => h)
  | _ :: _ => isTrue trivial

theorem nn_len : ∀ v : List Nat, NonNil v → 1 ≤ v.length
  | [], h => h.elim
  | _ :: _, _ => Nat.succ_le_succ (Nat.zero_le _)

/-- (v, w) is a factorization of f mod ℓ into reduced monic factors of positive degree. -/
abbrev Cand (m : Nat) (f : ZP) (v w : List Nat) : Prop :=
  NonNil v ∧ NonNil w ∧ PEqMod (Int.ofNat (m + 1 + 1)) (mulZ (polyV v) (polyV w)) f

def candD (m : Nat) (f : ZP) (v w : List Nat) : Decidable (Cand m f v w) :=
  match nnD v, nnD w, peqD m (mulZ (polyV v) (polyV w)) f with
  | isTrue a, isTrue b, isTrue c => isTrue ⟨a, b, c⟩
  | isFalse a, _, _ => isFalse (fun h => a h.1)
  | _, isFalse b, _ => isFalse (fun h => b h.2.1)
  | _, _, isFalse c => isFalse (fun h => c h.2.2)

theorem ne0 : ∀ n : Nat, (n = 0 → False) → Exists fun k => n = k + 1
  | 0, h => (h rfl).elim
  | k + 1, _ => ⟨k, rfl⟩

/-- **every monic f of positive degree has a monic irreducible factor mod ℓ = m + 2**. -/
theorem irr_ex (m : Nat) : ∀ (N : Nat) (f : ZP), Monic f → 1 ≤ degZ f → degZ f ≤ N →
    Exists fun g : ZP => IrrMod (m + 1 + 1) g ∧ DvdMod (m + 1 + 1) g f
  | 0, _, _, h1, hN => absurd (Nat.le_trans h1 hN) (Nat.not_succ_le_zero 0)
  | N + 1, f, hf, h1, hN =>
    match anyD (fun v => Exists fun w => w ∈ lensT (m + 1 + 1) (degZ f) ∧ Cand m f v w)
        (fun v => anyD (Cand m f v) (candD m f v) (lensT (m + 1 + 1) (degZ f))) (lensT (m + 1 + 1) (degZ f)) with
    | isTrue hD => match hD with
      | ⟨v, _, w, _, nv, nw, hpm⟩ =>
        have dr := deg_rel m (polyV v) (polyV w) f (monic_polyV v) (monic_polyV w) hf hpm
        have e1 : v.length + 1 ≤ w.length + v.length :=
          Nat.le_trans (Nat.le_of_eq (by lib_nat : v.length + 1 = 1 + v.length))
            (Nat.add_le_add_right (nn_len w nw) v.length)
        have e2 : w.length + v.length ≤ N + 1 := by
          rw [← deg_polyV w, ← deg_polyV v, dr]
          exact hN
        have hvN : degZ (polyV v) ≤ N := by
          rw [deg_polyV]
          exact Nat.le_of_succ_le_succ (Nat.le_trans e1 e2)
        have hv1 : 1 ≤ degZ (polyV v) := by
          rw [deg_polyV]
          exact nn_len v nv
        match irr_ex m N (polyV v) (monic_polyV v) hv1 hvN with
        | ⟨g, hg, ⟨q, hq⟩⟩ => ⟨g, hg, ⟨mulZ q (polyV w), dvd_mul _ g q (polyV v) (polyV w) f hq hpm⟩⟩
    | isFalse hD => ⟨f, ⟨hf, h1, fun a b ha hb hab =>
        match Nat.decEq (degZ a) 0, Nat.decEq (degZ b) 0 with
        | isTrue e, _ => Or.inl e
        | _, isTrue e => Or.inr e
        | isFalse ea, isFalse eb =>
          have dr := deg_rel m a b f ha hb hf hab
          match ne0 (degZ a) ea, ne0 (degZ b) eb with
          | ⟨ka, hka⟩, ⟨kb, hkb⟩ =>
            have la : degZ a ≤ degZ f := Nat.le_trans (Nat.le_add_left (degZ a) (degZ b)) (Nat.le_of_eq dr)
            have lb : degZ b ≤ degZ f := Nat.le_trans (Nat.le_add_right (degZ b) (degZ a)) (Nat.le_of_eq dr)
            (hD ⟨mkV (fun i => redI m (cf a i)) (degZ a),
              mem_lensT (m + 1 + 1) _ (lt_mkV (m + 1 + 1) _ (fun i => redI_lt m (cf a i)) (degZ a)) ka
                ((len_mkV _ _).trans hka) (degZ f) (by rw [← hka]; exact la),
              mkV (fun i => redI m (cf b i)) (degZ b),
              mem_lensT (m + 1 + 1) _ (lt_mkV (m + 1 + 1) _ (fun i => redI_lt m (cf b i)) (degZ b)) kb
                ((len_mkV _ _).trans hkb) (degZ f) (by rw [← hkb]; exact lb),
              by rw [hka]; exact trivial,
              by rw [hkb]; exact trivial,
              pm_trans _ _ _ _ (pm_mul2 _ _ _ _ _ (red_cong m a ha) (red_cong m b hb)) hab⟩).elim⟩,
      dvd_self _ f⟩

/-- **a place of F over every prime ℓ at which F.f is squarefree**. -/
theorem place_ex (F : NF) (l : Nat) (hl : PrimeN l) (hs : SqfreeMod l F.f) :
    Exists fun P : Place F => P.p = l :=
  match ZPRed2.le_ex hl.1 with
  | ⟨m, hm⟩ =>
    have hm' : l = m + 1 + 1 := hm.trans (by lib_nat)
    match irr_ex m (degZ F.f) F.f F.monic F.pos (Nat.le_refl _) with
    | ⟨g, hg, hd⟩ => ⟨⟨l, g, hl, hs, by rw [hm']; exact hg, by rw [hm']; exact hd⟩, rfl⟩

end IrrEx

#print axioms IrrEx.redI
#print axioms IrrEx.redI_lt
#print axioms IrrEx.sub_nat
#print axioms IrrEx.negS
#print axioms IrrEx.redI_spec
#print axioms IrrEx.dvd_of_red
#print axioms IrrEx.md0
#print axioms IrrEx.red_of_dvd
#print axioms IrrEx.dvdD
#print axioms IrrEx.not_unit
#print axioms IrrEx.not_unit
#print axioms IrrEx.allLt
#print axioms IrrEx.cf_far
#print axioms IrrEx.peqD
#print axioms IrrEx.anyD
#print axioms IrrEx.rng
#print axioms IrrEx.mem_rng
#print axioms IrrEx.consAll
#print axioms IrrEx.mem_consAll
#print axioms IrrEx.mem_app_l
#print axioms IrrEx.mem_app_r
#print axioms IrrEx.ext
#print axioms IrrEx.mem_ext
#print axioms IrrEx.tuples
#print axioms IrrEx.mem_tuples
#print axioms IrrEx.lensT
#print axioms IrrEx.mem_lensT
#print axioms IrrEx.polyV
#print axioms IrrEx.top_polyV
#print axioms IrrEx.monic_polyV
#print axioms IrrEx.deg_polyV
#print axioms IrrEx.mkV
#print axioms IrrEx.len_mkV
#print axioms IrrEx.lt_mkV
#print axioms IrrEx.cf_mkV
#print axioms IrrEx.red_cong
#print axioms IrrEx.pm_trans
#print axioms IrrEx.pm_mul_l
#print axioms IrrEx.pm_mul_r
#print axioms IrrEx.pm_mul2
#print axioms IrrEx.dvd_mul
#print axioms IrrEx.mul_one_r
#print axioms IrrEx.dvd_self
#print axioms IrrEx.deg_rel
#print axioms IrrEx.NonNil
#print axioms IrrEx.nnD
#print axioms IrrEx.nn_len
#print axioms IrrEx.Cand
#print axioms IrrEx.candD
#print axioms IrrEx.ne0
#print axioms IrrEx.irr_ex
#print axioms IrrEx.place_ex
