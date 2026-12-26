/-
  ym/GBox — T45, CL1-b3, step 4b, route 3, step 3-4c: the partition function of the periodic box with four free sides.
  s = (s0, s1, s2, s3) are the sides; σ z p is the sign of the plaquette (z, p).
    ZG        N! times the partition function truncated at the order N, on the links (z, μ) of the box s
    zg_val    its integrand is E_N of the action Act, a function of the link variables only
    swap01, swap12, swap23   **the exchange of two neighbouring directions leaves the partition function unchanged** (sides and signs are
              exchanged with it); these three generate all permutations of the four directions
    zg_box    for the sides 2^k, 2^k, 2^k, 2^(k+1) this is the partition function of ym/TwistBox
  Lean 4 core only, no axioms.
-/
import ym.Recode
import ym.LatKer

namespace GBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SliceKer LatKer Recode
open TwistGap UnitAct IntStar PlaqW
open TwistBox (St inc inc_lt rg rg_lt fm mem_fm pls sg YL)

/-! ## sites and links -/

def nx (s z : St) : Nat → St
  | 0 => (inc s.1 z.1, z.2.1, z.2.2.1, z.2.2.2)
  | 1 => (z.1, inc s.2.1 z.2.1, z.2.2.1, z.2.2.2)
  | 2 => (z.1, z.2.1, inc s.2.2.1 z.2.2.1, z.2.2.2)
  | _ + 3 => (z.1, z.2.1, z.2.2.1, inc s.2.2.2 z.2.2.2)

def InS (s z : St) : Prop := z.1 < s.1 ∧ z.2.1 < s.2.1 ∧ z.2.2.1 < s.2.2.1 ∧ z.2.2.2 < s.2.2.2

theorem nx_in (s z : St) (h : InS s z) : ∀ μ, InS s (nx s z μ)
  | 0 => ⟨inc_lt _ _ h.1, h.2⟩
  | 1 => ⟨h.1, inc_lt _ _ h.2.1, h.2.2⟩
  | 2 => ⟨h.1, h.2.1, inc_lt _ _ h.2.2.1, h.2.2.2⟩
  | _ + 3 => ⟨h.1, h.2.1, h.2.2.1, inc_lt _ _ h.2.2.2⟩

/-- the number of links -/
def nG (s : St) : Nat := s.1 * s.2.1 * s.2.2.1 * s.2.2.2 * 4

/-- the number of the link (z, μ) -/
def ix (s z : St) (μ : Nat) : Nat := (((z.1 * s.2.1 + z.2.1) * s.2.2.1 + z.2.2.1) * s.2.2.2 + z.2.2.2) * 4 + μ

def C4 (s : St) : Cod (St × Nat) (fun p => InS s p.1 ∧ p.2 < 4) (nG s) :=
  cmap (cprod (cprod (cprod (cprod (cnat s.1) (cnat s.2.1)) (cnat s.2.2.1)) (cnat s.2.2.2)) (cnat 4))
    (fun q => ((q.1.1.1.1, q.1.1.1.2, q.1.1.2, q.1.2), q.2)) (fun p => ((((p.1.1, p.1.2.1), p.1.2.2.1), p.1.2.2.2), p.2))
    (fun _ h => ⟨⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩, h.2⟩) (fun _ h => ⟨⟨⟨⟨h.1.1, h.1.2.1⟩, h.1.2.2.1⟩, h.1.2.2.2⟩, h.2⟩) (fun _ _ => rfl) (fun _ _ => rfl)

theorem ix_lt (s z : St) (μ : Nat) (h : InS s z) (hμ : μ < 4) : ix s z μ < nG s := (C4 s).lt (z, μ) ⟨h, hμ⟩

def ccast {K : Type} {V : K → Prop} {n m : Nat} (e : n = m) (A : Cod K V n) : Cod K V m :=
  ⟨A.enc, A.dec, fun k h => Nat.lt_of_lt_of_le (A.lt k h) (Nat.le_of_eq e), fun d h => A.val d (Nat.lt_of_lt_of_le h (Nat.le_of_eq e.symm)), A.de,
    fun d h => A.ed d (Nat.lt_of_lt_of_le h (Nat.le_of_eq e.symm))⟩

def stG (s : St) : List St := fm (fun a => fm (fun b => fm (fun c => fm (fun d => [(a, b, c, d)]) (rg s.2.2.2)) (rg s.2.2.1)) (rg s.2.1)) (rg s.1)

theorem stG_in (s z : St) (h : z ∈ stG s) : InS s z := by
  obtain ⟨a, ha, h⟩ := mem_fm _ _ _ h
  obtain ⟨b, hb, h⟩ := mem_fm _ _ _ h
  obtain ⟨c, hc, h⟩ := mem_fm _ _ _ h
  obtain ⟨d, hd, h⟩ := mem_fm _ _ _ h
  cases h with
  | head => exact ⟨rg_lt _ _ ha, rg_lt _ _ hb, rg_lt _ _ hc, rg_lt _ _ hd⟩
  | tail _ h' => nomatch h'

/-! ## sums -/

theorem ss_fm {A B : Type} (f : B → Q) (h : A → List B) : ∀ l : List A, ss f (fm h l) = ss (fun a => ss f (h a)) l
  | [] => rfl
  | a :: l => by
    show ss f (h a ++ fm h l) = ratR.add (ss f (h a)) (ss (fun a => ss f (h a)) l)
    rw [ss_app, ss_fm f h l]

theorem ss_one {B : Type} (f : B → Q) (b : B) : ss f [b] = f b := by
  show ratR.add (f b) ratR.zero = f b
  lib_ring

theorem ss_zero {A : Type} : ∀ l : List A, ss (fun _ => ratR.zero) l = ratR.zero
  | [] => rfl
  | _ :: l => by
    show ratR.add ratR.zero (ss (fun _ => ratR.zero) l) = ratR.zero
    rw [ss_zero l]
    lib_ring

theorem ss_add {A : Type} (f g : A → Q) : ∀ l : List A, ss (fun a => ratR.add (f a) (g a)) l = ratR.add (ss f l) (ss g l)
  | [] => by
    show ratR.zero = ratR.add ratR.zero ratR.zero
    lib_ring
  | a :: l => by
    show ratR.add (ratR.add (f a) (g a)) (ss (fun a => ratR.add (f a) (g a)) l) = ratR.add (ratR.add (f a) (ss f l)) (ratR.add (g a) (ss g l))
    rw [ss_add f g l]
    lib_ring

theorem ss_comm {A B : Type} (f : A → B → Q) (l : List A) : ∀ m : List B, ss (fun a => ss (f a) m) l = ss (fun b => ss (fun a => f a b) l) m
  | [] => ss_zero l
  | b :: m => by
    show ss (fun a => ratR.add (f a b) (ss (f a) m)) l = ratR.add (ss (fun a => f a b) l) (ss (fun b => ss (fun a => f a b) l) m)
    rw [ss_add, ss_comm f l m]

theorem ss_st (f : St → Q) (s : St) : ss f (stG s) = ss (fun a => ss (fun b => ss (fun c => ss (fun d => f (a, b, c, d)) (rg s.2.2.2)) (rg s.2.2.1)) (rg s.2.1)) (rg s.1) := by
  unfold stG
  rw [ss_fm]
  refine ss_ext _ _ _ (fun a _ => ?_)
  rw [ss_fm]
  refine ss_ext _ _ _ (fun b _ => ?_)
  rw [ss_fm]
  refine ss_ext _ _ _ (fun c _ => ?_)
  rw [ss_fm]
  exact ss_ext _ _ _ (fun d _ => ss_one f _)

/-! ## the action -/

/-- the plaquette (z; μ, ν) of the link variables u -/
def pl (s : St) (u : St → Nat → H4 Q) (z : St) (μ ν : Nat) : Q := re4 (u z μ) (u (nx s z μ) ν) (u (nx s z ν) μ) (u z ν)

def pt (s : St) (σ : St → Nat × Nat → Q) (β : Q) (u : St → Nat → H4 Q) (z : St) (p : Nat × Nat) : Q := ratR.mul (ratR.mul β (σ z p)) (pl s u z p.1 p.2)

def Act (s : St) (σ : St → Nat × Nat → Q) (β : Q) (u : St → Nat → H4 Q) : Q := ss (fun z => ss (pt s σ β u z) pls) (stG s)

theorem re4_rev (p q r s : H4 Q) : re4 p q r s = re4 s r q p := by
  cases p with | mk p0 pv =>
  cases pv with | mk p1 p2 p3 =>
  cases q with | mk q0 qv' =>
  cases qv' with | mk q1 q2 q3 =>
  cases r with | mk r0 rv =>
  cases rv with | mk r1 r2 r3 =>
  cases s with | mk s0 sv =>
  cases sv with | mk s1 s2 s3 =>
  dsimp only [re4, qm, qc, ng, dot, ad, TwistGap.sc, cr]
  lib_ring

theorem pl_sy (s : St) (u : St → Nat → H4 Q) (z : St) (μ ν : Nat) : pl s u z μ ν = pl s u z ν μ := re4_rev _ _ _ _

theorem all6 (P : Nat × Nat → Prop) (h1 : P (0, 1)) (h2 : P (0, 2)) (h3 : P (0, 3)) (h4 : P (1, 2)) (h5 : P (1, 3)) (h6 : P (2, 3)) : ∀ p, p ∈ pls → P p := fun p h => by
  cases h with
  | head => exact h1
  | tail _ h => cases h with
    | head => exact h2
    | tail _ h => cases h with
      | head => exact h3
      | tail _ h => cases h with
        | head => exact h4
        | tail _ h => cases h with
          | head => exact h5
          | tail _ h => cases h with
            | head => exact h6
            | tail _ h => nomatch h

theorem lt4 (P : Nat → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ μ, μ < 4 → P μ
  | 0, _ => h0
  | 1, _ => h1
  | 2, _ => h2
  | 3, _ => h3
  | n + 4, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 4 n))

theorem act_ext (s : St) (σ : St → Nat × Nat → Q) (β : Q) (u v : St → Nat → H4 Q) (h : ∀ z μ, InS s z → μ < 4 → u z μ = v z μ) : Act s σ β u = Act s σ β v :=
  ss_ext _ _ _ (fun z hz => ss_ext _ _ _ (fun p hp => by
    have a := stG_in s z hz
    have b := TwistBox.pls_lt p hp
    unfold pt pl
    rw [h z p.1 a b.1, h _ p.2 (nx_in s z a p.1) b.2, h _ p.1 (nx_in s z a p.2) b.1, h z p.2 a b.2]))

/-! ## the partition function -/

/-- the plaquettes with their signs and the numbers of their links -/
def Lg (s : St) (σ : St → Nat × Nat → Q) : List Pq :=
  fm (fun z => fm (fun p => [(σ z p, ix s z p.1, ix s (nx s z p.1) p.2, ix s (nx s z p.2) p.1, ix s z p.2)]) pls) (stG s)

theorem lg_lt (s : St) (σ : St → Nat × Nat → Q) (e : Pq) (h : e ∈ Lg s σ) : Lt (nG s) e := by
  obtain ⟨z, hz, h⟩ := mem_fm _ _ _ h
  obtain ⟨p, hp, h⟩ := mem_fm _ _ _ h
  have a := stG_in s z hz
  have b := TwistBox.pls_lt p hp
  cases h with
  | head => exact ⟨ix_lt s _ _ a b.1, ix_lt s _ _ (nx_in s z a _) b.2, ix_lt s _ _ (nx_in s z a _) b.1, ix_lt s _ _ a b.2⟩
  | tail _ h' => nomatch h'

/-- **the partition function of the box s** -/
def ZG (s : St) (σ : St → Nat × Nat → Q) (β : Q) (N : Nat) : Q := integN SU2 haarSU2 (nG s) (Eh (YL 2 β (Lg s σ)) N)

theorem lg_sum (s : St) (σ : St → Nat × Nat → Q) (β : Q) (f : Nat → H4 Q) : ss (tm β f) (Lg s σ) = Act s σ β (fun z μ => f (ix s z μ)) := by
  unfold Lg Act
  rw [ss_fm]
  refine ss_ext _ _ _ (fun z _ => ?_)
  rw [ss_fm]
  exact ss_ext _ _ _ (fun p _ => ss_one _ _)

/-- the integrand is a function of the link variables -/
theorem zg_val (s : St) (σ : St → Nat × Nat → Q) (β : Q) (N : Nat) (c : Cf) (hc : c.length = nG s) (uc : UC c) :
    evC SU2.N (Eh (YL 2 β (Lg s σ)) N) c = PolyJensen.E ratR (Act s σ β (fun z μ => lq c (ix s z μ))) N := by
  rw [← lg_sum s σ β (lq c), ← yl_val β c uc (Lg s σ) (fun e he => by
    rw [hc]
    exact lg_lt s σ e he)]
  exact eh_val _ N c

theorem lq_gt : ∀ (c : Cf) (d : Nat), d < c.length → lq c d = ⟨gt c d 0, ⟨gt c d 1, gt c d 2, gt c d 3⟩⟩
  | [], d, h => absurd h (Nat.not_lt_zero d)
  | _ :: _, 0, _ => rfl
  | _ :: c, d + 1, h => lq_gt c d (Nat.lt_of_succ_lt_succ h)

/-- equal link variables give equal quaternions; here d numbers the link in c and d' in c' -/
theorem lq_eq (c c' : Cf) (d' d : Nat) (h : d < c.length) (h' : d' < c'.length) (e : gt c d = gt c' d') : lq c' d' = lq c d := by
  rw [lq_gt c d h, lq_gt c' d' h', e]

/-- the ordered pair -/
def so (a b : Nat) : Nat × Nat := cond (Nat.blt a b) (a, b) (b, a)

theorem pl_so (s : St) (u : St → Nat → H4 Q) (z : St) (a b : Nat) : pl s u z (so a b).1 (so a b).2 = pl s u z a b := by
  unfold so
  cases Nat.blt a b with
  | true => rfl
  | false => exact pl_sy s u z b a

/-! ## the exchange of the directions 0 and 1 -/

def w01 (z : St) : St := (z.2.1, z.1, z.2.2.1, z.2.2.2)

def s01 : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => n + 2

/-- the signs in the exchanged box -/
def g01 (σ : St → Nat × Nat → Q) (z : St) (p : Nat × Nat) : Q := σ (w01 z) (so (s01 p.1) (s01 p.2))

theorem s01_lt : ∀ μ, μ < 4 → s01 μ < 4 := lt4 (fun μ => s01 μ < 4) (by decide) (by decide) (by decide) (by decide)

theorem s01_s : ∀ μ, μ < 4 → s01 (s01 μ) = μ := lt4 (fun μ => s01 (s01 μ) = μ) rfl rfl rfl rfl

theorem w01_in (s z : St) (h : InS (w01 s) z) : InS s (w01 z) := ⟨h.2.1, h.1, h.2.2.1, h.2.2.2⟩

theorem w01_in' (s z : St) (h : InS s z) : InS (w01 s) (w01 z) := ⟨h.2.1, h.1, h.2.2.1, h.2.2.2⟩

theorem st01 (s : St) (f : St → Q) : ss (fun z => f (w01 z)) (stG s) = ss f (stG (w01 s)) := by
  rw [ss_st, ss_st]
  exact ss_comm (fun a b => ss (fun c => ss (fun d => f (b, a, c, d)) (rg s.2.2.2)) (rg s.2.2.1)) (rg s.1) (rg s.2.1)

theorem nx01 (s z : St) : ∀ μ, μ < 4 → w01 (nx s z μ) = nx (w01 s) (w01 z) (s01 μ) :=
  lt4 (fun μ => w01 (nx s z μ) = nx (w01 s) (w01 z) (s01 μ)) rfl rfl rfl rfl

theorem pt01 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (u : St → Nat → H4 Q) (z : St) (p : Nat × Nat) (h1 : p.1 < 4) (h2 : p.2 < 4) :
    pt s (g01 σ) β (fun z μ => u (w01 z) (s01 μ)) z p = pt (w01 s) σ β u (w01 z) (so (s01 p.1) (s01 p.2)) := by
  unfold pt
  rw [pl_so]
  refine congrArg (ratR.mul (ratR.mul β (σ (w01 z) (so (s01 p.1) (s01 p.2))))) ?_
  show re4 (u (w01 z) (s01 p.1)) (u (w01 (nx s z p.1)) (s01 p.2)) (u (w01 (nx s z p.2)) (s01 p.1)) (u (w01 z) (s01 p.2)) = _
  rw [nx01 s z p.1 h1, nx01 s z p.2 h2]
  rfl

theorem in01 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (u : St → Nat → H4 Q) (z : St) :
    ss (pt s (g01 σ) β (fun z μ => u (w01 z) (s01 μ)) z) pls = ss (pt (w01 s) σ β u (w01 z)) pls := by
  rw [ss_ext _ (fun p => pt (w01 s) σ β u (w01 z) (so (s01 p.1) (s01 p.2))) pls (fun p hp => pt01 s σ β u z p (TwistBox.pls_lt p hp).1 (TwistBox.pls_lt p hp).2)]
  generalize pt (w01 s) σ β u (w01 z) = G
  show ratR.add (G (0, 1)) (ratR.add (G (1, 2)) (ratR.add (G (1, 3)) (ratR.add (G (0, 2)) (ratR.add (G (0, 3)) (ratR.add (G (2, 3)) (ratR.zero)))))) = ratR.add (G (0, 1)) (ratR.add (G (0, 2)) (ratR.add (G (0, 3)) (ratR.add (G (1, 2)) (ratR.add (G (1, 3)) (ratR.add (G (2, 3)) (ratR.zero))))))
  generalize G (0, 1) = a0
  generalize G (0, 2) = a1
  generalize G (0, 3) = a2
  generalize G (1, 2) = a3
  generalize G (1, 3) = a4
  generalize G (2, 3) = a5
  lib_ring

theorem act01 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (u : St → Nat → H4 Q) :
    Act s (g01 σ) β (fun z μ => u (w01 z) (s01 μ)) = Act (w01 s) σ β u :=
  (ss_ext _ _ (stG s) (fun z _ => in01 s σ β u z)).trans (st01 s (fun z => ss (pt (w01 s) σ β u z) pls))

theorem n01 (s : St) : nG (w01 s) = nG s := by
  show s.2.1 * s.1 * s.2.2.1 * s.2.2.2 * 4 = s.1 * s.2.1 * s.2.2.1 * s.2.2.2 * 4
  lib_nat

/-- the links of the box s numbered as those of the exchanged box -/
def c01 (s : St) : Cod (St × Nat) (fun p => InS s p.1 ∧ p.2 < 4) (nG s) :=
  ccast (n01 s) (cmap (C4 (w01 s)) (fun p => (w01 p.1, s01 p.2)) (fun p => (w01 p.1, s01 p.2))
    (fun p h => ⟨w01_in s p.1 h.1, s01_lt p.2 h.2⟩) (fun p h => ⟨w01_in' s p.1 h.1, s01_lt p.2 h.2⟩)
    (fun p h => (congrArg (fun m => (p.1, m)) (s01_s p.2 h.2) : (p.1, s01 (s01 p.2)) = (p.1, p.2)))
    (fun p h => (congrArg (fun m => (p.1, m)) (s01_s p.2 h.2) : (p.1, s01 (s01 p.2)) = (p.1, p.2))))

/-- **the exchange of the directions 0 and 1** -/
theorem swap01 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (N : Nat) : ZG s (g01 σ) β N = ZG (w01 s) σ β N := by
  unfold ZG
  rw [n01 s]
  refine (int_recode (C4 s) (c01 s) _ _ (fun c c' hc hc' uc uc' h => ?_)).symm
  rw [zg_val (w01 s) σ β N c (hc.trans (n01 s).symm) uc, zg_val s (g01 σ) β N c' hc' uc', ← act01]
  refine congrArg (fun a => PolyJensen.E ratR a N) (act_ext s _ β _ _ (fun z μ hz hμ => ?_))
  refine (lq_eq c c' _ _ ?_ ?_ (h (z, μ) ⟨hz, hμ⟩).symm).symm
  · rw [hc]
    exact (c01 s).lt (z, μ) ⟨hz, hμ⟩
  · rw [hc']
    exact (C4 s).lt (z, μ) ⟨hz, hμ⟩

/-! ## the exchange of the directions 1 and 2 -/

def w12 (z : St) : St := (z.1, z.2.2.1, z.2.1, z.2.2.2)

def s12 : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | n + 3 => n + 3

/-- the signs in the exchanged box -/
def g12 (σ : St → Nat × Nat → Q) (z : St) (p : Nat × Nat) : Q := σ (w12 z) (so (s12 p.1) (s12 p.2))

theorem s12_lt : ∀ μ, μ < 4 → s12 μ < 4 := lt4 (fun μ => s12 μ < 4) (by decide) (by decide) (by decide) (by decide)

theorem s12_s : ∀ μ, μ < 4 → s12 (s12 μ) = μ := lt4 (fun μ => s12 (s12 μ) = μ) rfl rfl rfl rfl

theorem w12_in (s z : St) (h : InS (w12 s) z) : InS s (w12 z) := ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

theorem w12_in' (s z : St) (h : InS s z) : InS (w12 s) (w12 z) := ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

theorem st12 (s : St) (f : St → Q) : ss (fun z => f (w12 z)) (stG s) = ss f (stG (w12 s)) := by
  rw [ss_st, ss_st]
  exact ss_ext _ _ (rg s.1) (fun a _ => ss_comm (fun b c => ss (fun d => f (a, c, b, d)) (rg s.2.2.2)) (rg s.2.1) (rg s.2.2.1))

theorem nx12 (s z : St) : ∀ μ, μ < 4 → w12 (nx s z μ) = nx (w12 s) (w12 z) (s12 μ) :=
  lt4 (fun μ => w12 (nx s z μ) = nx (w12 s) (w12 z) (s12 μ)) rfl rfl rfl rfl

theorem pt12 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (u : St → Nat → H4 Q) (z : St) (p : Nat × Nat) (h1 : p.1 < 4) (h2 : p.2 < 4) :
    pt s (g12 σ) β (fun z μ => u (w12 z) (s12 μ)) z p = pt (w12 s) σ β u (w12 z) (so (s12 p.1) (s12 p.2)) := by
  unfold pt
  rw [pl_so]
  refine congrArg (ratR.mul (ratR.mul β (σ (w12 z) (so (s12 p.1) (s12 p.2))))) ?_
  show re4 (u (w12 z) (s12 p.1)) (u (w12 (nx s z p.1)) (s12 p.2)) (u (w12 (nx s z p.2)) (s12 p.1)) (u (w12 z) (s12 p.2)) = _
  rw [nx12 s z p.1 h1, nx12 s z p.2 h2]
  rfl

theorem in12 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (u : St → Nat → H4 Q) (z : St) :
    ss (pt s (g12 σ) β (fun z μ => u (w12 z) (s12 μ)) z) pls = ss (pt (w12 s) σ β u (w12 z)) pls := by
  rw [ss_ext _ (fun p => pt (w12 s) σ β u (w12 z) (so (s12 p.1) (s12 p.2))) pls (fun p hp => pt12 s σ β u z p (TwistBox.pls_lt p hp).1 (TwistBox.pls_lt p hp).2)]
  generalize pt (w12 s) σ β u (w12 z) = G
  show ratR.add (G (0, 2)) (ratR.add (G (0, 1)) (ratR.add (G (0, 3)) (ratR.add (G (1, 2)) (ratR.add (G (2, 3)) (ratR.add (G (1, 3)) (ratR.zero)))))) = ratR.add (G (0, 1)) (ratR.add (G (0, 2)) (ratR.add (G (0, 3)) (ratR.add (G (1, 2)) (ratR.add (G (1, 3)) (ratR.add (G (2, 3)) (ratR.zero))))))
  generalize G (0, 1) = a0
  generalize G (0, 2) = a1
  generalize G (0, 3) = a2
  generalize G (1, 2) = a3
  generalize G (1, 3) = a4
  generalize G (2, 3) = a5
  lib_ring

theorem act12 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (u : St → Nat → H4 Q) :
    Act s (g12 σ) β (fun z μ => u (w12 z) (s12 μ)) = Act (w12 s) σ β u :=
  (ss_ext _ _ (stG s) (fun z _ => in12 s σ β u z)).trans (st12 s (fun z => ss (pt (w12 s) σ β u z) pls))

theorem n12 (s : St) : nG (w12 s) = nG s := by
  show s.1 * s.2.2.1 * s.2.1 * s.2.2.2 * 4 = s.1 * s.2.1 * s.2.2.1 * s.2.2.2 * 4
  lib_nat

/-- the links of the box s numbered as those of the exchanged box -/
def c12 (s : St) : Cod (St × Nat) (fun p => InS s p.1 ∧ p.2 < 4) (nG s) :=
  ccast (n12 s) (cmap (C4 (w12 s)) (fun p => (w12 p.1, s12 p.2)) (fun p => (w12 p.1, s12 p.2))
    (fun p h => ⟨w12_in s p.1 h.1, s12_lt p.2 h.2⟩) (fun p h => ⟨w12_in' s p.1 h.1, s12_lt p.2 h.2⟩)
    (fun p h => (congrArg (fun m => (p.1, m)) (s12_s p.2 h.2) : (p.1, s12 (s12 p.2)) = (p.1, p.2)))
    (fun p h => (congrArg (fun m => (p.1, m)) (s12_s p.2 h.2) : (p.1, s12 (s12 p.2)) = (p.1, p.2))))

/-- **the exchange of the directions 1 and 2** -/
theorem swap12 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (N : Nat) : ZG s (g12 σ) β N = ZG (w12 s) σ β N := by
  unfold ZG
  rw [n12 s]
  refine (int_recode (C4 s) (c12 s) _ _ (fun c c' hc hc' uc uc' h => ?_)).symm
  rw [zg_val (w12 s) σ β N c (hc.trans (n12 s).symm) uc, zg_val s (g12 σ) β N c' hc' uc', ← act12]
  refine congrArg (fun a => PolyJensen.E ratR a N) (act_ext s _ β _ _ (fun z μ hz hμ => ?_))
  refine (lq_eq c c' _ _ ?_ ?_ (h (z, μ) ⟨hz, hμ⟩).symm).symm
  · rw [hc]
    exact (c12 s).lt (z, μ) ⟨hz, hμ⟩
  · rw [hc']
    exact (C4 s).lt (z, μ) ⟨hz, hμ⟩

/-! ## the exchange of the directions 2 and 3 -/

def w23 (z : St) : St := (z.1, z.2.1, z.2.2.2, z.2.2.1)

def s23 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | _ + 3 => 2

/-- the signs in the exchanged box -/
def g23 (σ : St → Nat × Nat → Q) (z : St) (p : Nat × Nat) : Q := σ (w23 z) (so (s23 p.1) (s23 p.2))

theorem s23_lt : ∀ μ, μ < 4 → s23 μ < 4 := lt4 (fun μ => s23 μ < 4) (by decide) (by decide) (by decide) (by decide)

theorem s23_s : ∀ μ, μ < 4 → s23 (s23 μ) = μ := lt4 (fun μ => s23 (s23 μ) = μ) rfl rfl rfl rfl

theorem w23_in (s z : St) (h : InS (w23 s) z) : InS s (w23 z) := ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩

theorem w23_in' (s z : St) (h : InS s z) : InS (w23 s) (w23 z) := ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩

theorem st23 (s : St) (f : St → Q) : ss (fun z => f (w23 z)) (stG s) = ss f (stG (w23 s)) := by
  rw [ss_st, ss_st]
  exact ss_ext _ _ (rg s.1) (fun a _ => ss_ext _ _ (rg s.2.1) (fun b _ => ss_comm (fun c d => f (a, b, d, c)) (rg s.2.2.1) (rg s.2.2.2)))

theorem nx23 (s z : St) : ∀ μ, μ < 4 → w23 (nx s z μ) = nx (w23 s) (w23 z) (s23 μ) :=
  lt4 (fun μ => w23 (nx s z μ) = nx (w23 s) (w23 z) (s23 μ)) rfl rfl rfl rfl

theorem pt23 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (u : St → Nat → H4 Q) (z : St) (p : Nat × Nat) (h1 : p.1 < 4) (h2 : p.2 < 4) :
    pt s (g23 σ) β (fun z μ => u (w23 z) (s23 μ)) z p = pt (w23 s) σ β u (w23 z) (so (s23 p.1) (s23 p.2)) := by
  unfold pt
  rw [pl_so]
  refine congrArg (ratR.mul (ratR.mul β (σ (w23 z) (so (s23 p.1) (s23 p.2))))) ?_
  show re4 (u (w23 z) (s23 p.1)) (u (w23 (nx s z p.1)) (s23 p.2)) (u (w23 (nx s z p.2)) (s23 p.1)) (u (w23 z) (s23 p.2)) = _
  rw [nx23 s z p.1 h1, nx23 s z p.2 h2]
  rfl

theorem in23 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (u : St → Nat → H4 Q) (z : St) :
    ss (pt s (g23 σ) β (fun z μ => u (w23 z) (s23 μ)) z) pls = ss (pt (w23 s) σ β u (w23 z)) pls := by
  rw [ss_ext _ (fun p => pt (w23 s) σ β u (w23 z) (so (s23 p.1) (s23 p.2))) pls (fun p hp => pt23 s σ β u z p (TwistBox.pls_lt p hp).1 (TwistBox.pls_lt p hp).2)]
  generalize pt (w23 s) σ β u (w23 z) = G
  show ratR.add (G (0, 1)) (ratR.add (G (0, 3)) (ratR.add (G (0, 2)) (ratR.add (G (1, 3)) (ratR.add (G (1, 2)) (ratR.add (G (2, 3)) (ratR.zero)))))) = ratR.add (G (0, 1)) (ratR.add (G (0, 2)) (ratR.add (G (0, 3)) (ratR.add (G (1, 2)) (ratR.add (G (1, 3)) (ratR.add (G (2, 3)) (ratR.zero))))))
  generalize G (0, 1) = a0
  generalize G (0, 2) = a1
  generalize G (0, 3) = a2
  generalize G (1, 2) = a3
  generalize G (1, 3) = a4
  generalize G (2, 3) = a5
  lib_ring

theorem act23 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (u : St → Nat → H4 Q) :
    Act s (g23 σ) β (fun z μ => u (w23 z) (s23 μ)) = Act (w23 s) σ β u :=
  (ss_ext _ _ (stG s) (fun z _ => in23 s σ β u z)).trans (st23 s (fun z => ss (pt (w23 s) σ β u z) pls))

theorem n23 (s : St) : nG (w23 s) = nG s := by
  show s.1 * s.2.1 * s.2.2.2 * s.2.2.1 * 4 = s.1 * s.2.1 * s.2.2.1 * s.2.2.2 * 4
  lib_nat

/-- the links of the box s numbered as those of the exchanged box -/
def c23 (s : St) : Cod (St × Nat) (fun p => InS s p.1 ∧ p.2 < 4) (nG s) :=
  ccast (n23 s) (cmap (C4 (w23 s)) (fun p => (w23 p.1, s23 p.2)) (fun p => (w23 p.1, s23 p.2))
    (fun p h => ⟨w23_in s p.1 h.1, s23_lt p.2 h.2⟩) (fun p h => ⟨w23_in' s p.1 h.1, s23_lt p.2 h.2⟩)
    (fun p h => (congrArg (fun m => (p.1, m)) (s23_s p.2 h.2) : (p.1, s23 (s23 p.2)) = (p.1, p.2)))
    (fun p h => (congrArg (fun m => (p.1, m)) (s23_s p.2 h.2) : (p.1, s23 (s23 p.2)) = (p.1, p.2))))

/-- **the exchange of the directions 2 and 3** -/
theorem swap23 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (N : Nat) : ZG s (g23 σ) β N = ZG (w23 s) σ β N := by
  unfold ZG
  rw [n23 s]
  refine (int_recode (C4 s) (c23 s) _ _ (fun c c' hc hc' uc uc' h => ?_)).symm
  rw [zg_val (w23 s) σ β N c (hc.trans (n23 s).symm) uc, zg_val s (g23 σ) β N c' hc' uc', ← act23]
  refine congrArg (fun a => PolyJensen.E ratR a N) (act_ext s _ β _ _ (fun z μ hz hμ => ?_))
  refine (lq_eq c c' _ _ ?_ ?_ (h (z, μ) ⟨hz, hμ⟩).symm).symm
  · rw [hc]
    exact (c23 s).lt (z, μ) ⟨hz, hμ⟩
  · rw [hc']
    exact (C4 s).lt (z, μ) ⟨hz, hμ⟩

/-! ## the box of the coupling -/

/-- **the partition functions of ym/TwistBox** -/
theorem zg_box (F : List (Nat × Nat)) (k : Nat) (β : Q) (N : Nat) :
    ZG (2 ^ k, 2 ^ k, 2 ^ k, 2 ^ (k + 1)) (sg F) β N = TwistBox.TZ SU2 haarSU2 HaarOKSU2.haar_ok F k β N :=
  int_eq (nG (2 ^ k, 2 ^ k, 2 ^ k, 2 ^ (k + 1))) _ _ (fun c _ _ =>
    (eh_val (YL 2 β (Lg (2 ^ k, 2 ^ k, 2 ^ k, 2 ^ (k + 1)) (sg F))) N c).trans
      (LinkSign.ev_EHg SU2 haarSU2 HaarOKSU2.haar_ok (TwistBox.nL k) (valOf 8 c) (TwistBox.YF SU2 F k β) N).symm)

end GBox

#print axioms GBox.zg_val
#print axioms GBox.swap01
#print axioms GBox.swap12
#print axioms GBox.swap23
#print axioms GBox.zg_box
