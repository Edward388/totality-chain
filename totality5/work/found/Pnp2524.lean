/-
  T330 piece 2524. found/Pnp2524 -- W37 tool (cc), step: depth-2 MOD_6 formulas with an arbitrary top accepting set.
  Walls avoided: W47 (target AND), W38/B6 (no approximation), W8; this piece places W53 exactly.
  The top gate reads N = k0 + #{true bottom gates} and outputs A (N mod 2, N mod 3) for an arbitrary accepting set
  A : Bool -> S3 -> Bool (topA). If the formula computes AND_n, let (p0, q0) be the value at 1^n; then A p0 q0 = true
  and every other input lands in the false set of A. If A is true on the whole parity class of p0, the parity of N
  computes AND_n (shifted by k0 + 1 when p0 = false), so 3^n <= 2^n (1 + wt G) (top_par, F_4 measure of Pnp2496).
  If A is true on the whole mod-3 class of q0, [N = q0 mod 3] computes AND_n; over F_3 this is 1 + 2 (N - q0)^2, a
  sum of 1 + (1 + wt3 G)^2 characters, so 2^n <= 1 + (1 + wt3 G)^2 (z3_and, top_m3). Otherwise the false set meets
  both classes (Hard). dep2_top decides the three cases by finite case analysis (no excluded middle). The Caussinus
  form [N != 0 mod 6] is never Hard (neq0_easy, giving Pnp2498 again), and the IKK top set {0} is always Hard
  (zero_hard): W53 is exactly the Hard top sets.
    * topA, tS, shift_z, shift_o, emb_not, top_one, top_par, z3_and, top_m3, Hard, dep2_top, neq0, neq0_easy, zero0,
      zero_hard.
  CIC dependence: none.
-/
import found.Pnp2498
import lib.Semi
namespace Found.Pnp2524
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2467 (prodL len_prod)
open Found.Pnp2468 (emb tab tab_congr tab_and emb_and)
open Found.Pnp2469 (E scale sumF sumF_scale sumF_prod tab_sumF len_scale chiE)
open Found.Pnp2492 (S3)
open Found.Pnp2493 (addS nzB andB)
open Found.Pnp2496 (par m3 BG wt par_add m3_add par_and topP)
open Found.Pnp2497 (sumB topM topL gFs VG3 wt3 sum_top len_gFs z_one)
open Found.Pnp2498 (sumL topP_eq ones and_ones len_ones and_ones' m3_bridge and_lst len_lst)

/-- Depth-2 MOD_6 formula with an arbitrary top accepting set A on (N mod 2, N mod 3). -/
def topA (A : Bool -> S3 -> Bool) (G : List BG) (k0 : Nat) (x : List Bool) : Bool :=
  A (par (k0 + sumL x G)) (m3 (k0 + sumL x G))

/-- The shift that moves residue q to 0 mod 3. -/
def tS : S3 -> Nat
  | .s0 => 0
  | .s1 => 2
  | .s2 => 1

theorem shift_z : forall q r : S3, (r = q -> False) -> nzB (addS (m3 (tS q)) r) = true
  | .s0, .s0, h => absurd rfl h
  | .s0, .s1, _ => rfl
  | .s0, .s2, _ => rfl
  | .s1, .s0, _ => rfl
  | .s1, .s1, h => absurd rfl h
  | .s1, .s2, _ => rfl
  | .s2, .s0, _ => rfl
  | .s2, .s1, _ => rfl
  | .s2, .s2, h => absurd rfl h

theorem shift_o : forall q : S3, nzB (addS (m3 (tS q)) q) = false
  | .s0 => rfl
  | .s1 => rfl
  | .s2 => rfl

theorem emb_not : forall b : Bool, emb (!b) = zadd a1 (zmul a2 (emb b))
  | false => rfl
  | true => rfl

theorem top_one (n : Nat) (A : Bool -> S3 -> Bool) (G : List BG) (k0 : Nat)
    (h : forall x : List Bool, x.length = n -> topA A G k0 x = andB x) :
    A (par (k0 + sumL (ones n) G)) (m3 (k0 + sumL (ones n) G)) = true := by
  have t := h (ones n) (len_ones n)
  rw [and_ones'] at t
  exact t

/-- **Parity case**: if A is true on the whole parity class of the value at 1^n, then 3^n <= 2^n (1 + wt G). -/
theorem top_par (n : Nat) (A : Bool -> S3 -> Bool) (G : List BG) (k0 : Nat)
    (h : forall x : List Bool, x.length = n -> topA A G k0 x = andB x)
    (hA : forall q : S3, A (par (k0 + sumL (ones n) G)) q = true) : 3 ^ n <= 2 ^ n * (1 + wt G) := by
  have one_case : forall x : List Bool, x.length = n -> andB x = true -> x = ones n := by
    intro x hx ha; rw [and_ones x ha, hx]
  have no_case : forall x : List Bool, x.length = n -> andB x = false ->
      par (k0 + sumL x G) = par (k0 + sumL (ones n) G) -> False := by
    intro x hx ha he
    have t := h x hx
    rw [ha] at t
    have t2 : topA A G k0 x = true := by
      show A (par (k0 + sumL x G)) (m3 (k0 + sumL x G)) = true
      rw [he]; exact hA _
    rw [t2] at t; exact Bool.noConfusion t
  cases hp : par (k0 + sumL (ones n) G) with
  | true =>
    apply par_and n G k0
    intro x hx
    rw [topP_eq]
    cases ha : andB x with
    | true => rw [one_case x hx ha]; exact hp
    | false =>
      cases e : par (k0 + sumL x G) with
      | false => rfl
      | true => exact absurd (e.trans hp.symm) (no_case x hx ha)
  | false =>
    apply par_and n G (k0 + 1)
    intro x hx
    rw [topP_eq]
    have e1 : par (k0 + 1 + sumL x G) = !(par (k0 + sumL x G)) := by
      rw [par_add (k0 + 1) (sumL x G), par_add k0 (sumL x G)]
      show xor (!(par k0)) (par (sumL x G)) = _
      cases par k0 <;> cases par (sumL x G) <;> rfl
    rw [e1]
    cases ha : andB x with
    | true => rw [one_case x hx ha, hp]; rfl
    | false =>
      cases e : par (k0 + sumL x G) with
      | true => rfl
      | false => exact absurd (e.trans hp.symm) (no_case x hx ha)

/-- **Mod-3 zero test over F_3**: if [k1 + #gates = 0 mod 3] computes AND_n then 2^n <= 1 + (1 + wt3 G)^2. -/
theorem z3_and (n : Nat) (G : List BG) (k1 : Nat) (hv : VG3 n G)
    (h : forall y : Nat -> Bool, (!(topM G k1 y)) = Found.Pnp2468.andB n y) :
    2 ^ n <= 1 + (1 + wt3 G) * (1 + wt3 G) := by
  have e1 : tab n (sumF n ((a1, E) :: scale a2 (prodL (topL G k1) (topL G k1)))) = andT n := by
    rw [tab_congr n _ (Found.Pnp2468.andF n) (fun y => by
      show zadd (zmul a1 (Found.Pnp2468.chiF n E y)) (sumF n (scale a2 (prodL (topL G k1) (topL G k1))) y) = _
      rw [chiE, z_one, sumF_scale, sum_top n y G k1 hv, ← emb_not, h y, emb_and]), tab_and]
  rw [tab_sumF] at e1
  have hl : ((a1, E) :: scale a2 (prodL (topL G k1) (topL G k1))).length = 1 + (1 + wt3 G) * (1 + wt3 G) := by
    show (scale a2 (prodL (topL G k1) (topL G k1))).length + 1 = _
    rw [len_scale, len_prod]
    show ((gFs G).length + 1) * ((gFs G).length + 1) + 1 = _
    rw [len_gFs, Nat.add_comm (wt3 G) 1, Nat.add_comm _ 1]
  rw [← hl]
  exact and_rank n _ e1

/-- **Mod-3 case**: if A is true on the whole mod-3 class of the value at 1^n, then 2^n <= 1 + (1 + wt3 G)^2. -/
theorem top_m3 (n : Nat) (A : Bool -> S3 -> Bool) (G : List BG) (k0 : Nat) (hv : VG3 n G)
    (h : forall x : List Bool, x.length = n -> topA A G k0 x = andB x)
    (hA : forall p : Bool, A p (m3 (k0 + sumL (ones n) G)) = true) :
    2 ^ n <= 1 + (1 + wt3 G) * (1 + wt3 G) := by
  have one_case : forall x : List Bool, x.length = n -> andB x = true -> x = ones n := by
    intro x hx ha; rw [and_ones x ha, hx]
  have no_case : forall x : List Bool, x.length = n -> andB x = false ->
      m3 (k0 + sumL x G) = m3 (k0 + sumL (ones n) G) -> False := by
    intro x hx ha he
    have t := h x hx
    rw [ha] at t
    have t2 : topA A G k0 x = true := by
      show A (par (k0 + sumL x G)) (m3 (k0 + sumL x G)) = true
      rw [he]; exact hA _
    rw [t2] at t; exact Bool.noConfusion t
  have key : forall s : Nat, m3 (tS (m3 (k0 + sumL (ones n) G)) + k0 + s) =
      addS (m3 (tS (m3 (k0 + sumL (ones n) G)))) (m3 (k0 + s)) := by
    intro s; rw [Nat.add_assoc, m3_add]
  refine z3_and n G (tS (m3 (k0 + sumL (ones n) G)) + k0) hv (fun y => ?_)
  show (!(nzB (m3 (tS (m3 (k0 + sumL (ones n) G)) + k0 + sumB y G)))) = _
  have mb := m3_bridge n G (tS (m3 (k0 + sumL (ones n) G)) + k0) hv y
  rw [show nzB (m3 (tS (m3 (k0 + sumL (ones n) G)) + k0 + sumB y G)) =
      topM G (tS (m3 (k0 + sumL (ones n) G)) + k0) y from rfl, mb, and_lst, key]
  have hx := len_lst n y
  generalize Found.Pnp2480.lst y n = x at hx ⊢
  cases ha : andB x with
  | true => rw [one_case x hx ha, shift_o]; rfl
  | false => rw [shift_z _ _ (no_case x hx ha)]; rfl

/-- The top sets the two cases do not cover: the false set meets both classes of the value (p0, q0). -/
def Hard (A : Bool -> S3 -> Bool) (p0 : Bool) (q0 : S3) : Prop :=
  (Exists fun q : S3 => A p0 q = false) /\ (Exists fun p : Bool => A p q0 = false)

/-- **Depth-2 MOD_6 formulas with any top set**: computing AND_n forces the Hard case or an exponential bound. -/
theorem dep2_top (n : Nat) (A : Bool -> S3 -> Bool) (G : List BG) (k0 : Nat) (hv : VG3 n G)
    (h : forall x : List Bool, x.length = n -> topA A G k0 x = andB x) :
    Hard A (par (k0 + sumL (ones n) G)) (m3 (k0 + sumL (ones n) G)) \/
    3 ^ n <= 2 ^ n * (1 + wt G) \/ 2 ^ n <= 1 + (1 + wt3 G) * (1 + wt3 G) := by
  have P := top_par n A G k0 h
  have M := top_m3 n A G k0 hv h
  generalize par (k0 + sumL (ones n) G) = p0 at P M ⊢
  generalize m3 (k0 + sumL (ones n) G) = q0 at P M ⊢
  have par_or : (forall q : S3, A p0 q = true) \/ Exists fun q : S3 => A p0 q = false := by
    cases e0 : A p0 .s0 with
    | false => exact Or.inr ⟨.s0, e0⟩
    | true =>
      cases e1 : A p0 .s1 with
      | false => exact Or.inr ⟨.s1, e1⟩
      | true =>
        cases e2 : A p0 .s2 with
        | false => exact Or.inr ⟨.s2, e2⟩
        | true => exact Or.inl (fun q => match q with
          | .s0 => e0
          | .s1 => e1
          | .s2 => e2)
  have m3_or : (forall p : Bool, A p q0 = true) \/ Exists fun p : Bool => A p q0 = false := by
    cases e0 : A false q0 with
    | false => exact Or.inr ⟨false, e0⟩
    | true =>
      cases e1 : A true q0 with
      | false => exact Or.inr ⟨true, e1⟩
      | true => exact Or.inl (fun p => match p with
        | false => e0
        | true => e1)
  cases par_or with
  | inl a => exact Or.inr (Or.inl (P a))
  | inr a =>
    cases m3_or with
    | inl b => exact Or.inr (Or.inr (M b))
    | inr b => exact Or.inl ⟨a, b⟩

/-- The Caussinus top set [N != 0 mod 6]. -/
def neq0 (p : Bool) (q : S3) : Bool := p || nzB q

theorem neq0_easy : forall (p : Bool) (q : S3), neq0 p q = true -> Hard neq0 p q -> False
  | true, _, _, hh => match hh.1 with
    | ⟨_, e⟩ => Bool.noConfusion e
  | false, .s1, _, hh => match hh.2 with
    | ⟨false, e⟩ => Bool.noConfusion e
    | ⟨true, e⟩ => Bool.noConfusion e
  | false, .s2, _, hh => match hh.2 with
    | ⟨false, e⟩ => Bool.noConfusion e
    | ⟨true, e⟩ => Bool.noConfusion e
  | false, .s0, t, _ => Bool.noConfusion t

/-- The IKK top set {0}. -/
def zero0 (p : Bool) (q : S3) : Bool := !(p || nzB q)

theorem zero_hard : forall (p : Bool) (q : S3), zero0 p q = true -> Hard zero0 p q
  | false, .s0, _ => ⟨⟨.s1, rfl⟩, ⟨true, rfl⟩⟩
  | false, .s1, t => Bool.noConfusion t
  | false, .s2, t => Bool.noConfusion t
  | true, .s0, t => Bool.noConfusion t
  | true, .s1, t => Bool.noConfusion t
  | true, .s2, t => Bool.noConfusion t

end Found.Pnp2524

#print axioms Found.Pnp2524.shift_z
#print axioms Found.Pnp2524.shift_o
#print axioms Found.Pnp2524.emb_not
#print axioms Found.Pnp2524.top_one
#print axioms Found.Pnp2524.top_par
#print axioms Found.Pnp2524.z3_and
#print axioms Found.Pnp2524.top_m3
#print axioms Found.Pnp2524.dep2_top
#print axioms Found.Pnp2524.neq0_easy
#print axioms Found.Pnp2524.zero_hard
