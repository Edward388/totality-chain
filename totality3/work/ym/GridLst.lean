/-
  ym/GridLst — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14l): lists of plaquettes over a grid of sites, the exchanges of the directions, and one direction filled.
    gr m X Y Z T p     the plaquettes of the plane p at the sites with coordinates in X, Y, Z, T, each m times
    Dq                 the insertion qd of ym/DefSwap with all signs 1;  it depends on the product of the defects only (dq_eq)
    sw01, sw12, sw23   **the insertion of a grid is that of the exchanged grid in the exchanged box**
    ft                 **planes that contain the last direction: the chessboard inequality from T = [0] to all the times**
    fs                 **planes that do not: from T = [1] to all the odd times**
  The combination of the four directions is not carried out here.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ChessSlc
import ym.ChessEvn
import ym.InsSwap

namespace GridLst

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos SliceKer LatKer BoxKer StepAct TrBox TrFlux LimLe GSeq
open TwistGap UnitAct
open TwistBox (St pls)
open RadMom (ab)
open GBox
open BoxDbl (b2)
open FluxSwap (s0)
open ObsSwap (Oz OkS xl ok01 ok12 ok23)
open DefSwap (qd vD df1 dI qd_val qd01 qd12 qd23 qd_sg)
open ChessWord (rp p2)
open ChessBox (oz_n)
open ChessSlc (ex)
open ChessChn (Ch)
open LinkOut (int_eq)

/-! ## lists over coordinates -/

def bd {A : Type} (F : Nat → List A) : List Nat → List A
  | [] => []
  | x :: X => F x ++ bd F X

def rep {A : Type} (e : A) : Nat → List A
  | 0 => []
  | m + 1 => e :: rep e m

theorem bd_ext {A : Type} (F G : Nat → List A) (h : ∀ x, F x = G x) : ∀ X, bd F X = bd G X
  | [] => rfl
  | x :: X => by
    show F x ++ bd F X = G x ++ bd G X
    rw [h x, bd_ext F G h X]

/-- **the grid** -/
def gr (m : Nat) (X Y Z T : List Nat) (p : Nat × Nat) : Oz := bd (fun t => bd (fun z => bd (fun y => bd (fun x => rep ((x, y, z, t), p) m) X) Y) Z) T

/-! ## products -/

def pl' (f : Nat → Q) : List Nat → Q
  | [] => ratR.one
  | x :: X => ratR.mul (f x) (pl' f X)

theorem pl_ext (f h : Nat → Q) (e : ∀ x, f x = h x) : ∀ X, pl' f X = pl' h X
  | [] => rfl
  | x :: X => by
    show ratR.mul (f x) (pl' f X) = ratR.mul (h x) (pl' h X)
    rw [e x, pl_ext f h e X]

theorem pl_ml (f h : Nat → Q) : ∀ X, pl' (fun x => ratR.mul (f x) (h x)) X = ratR.mul (pl' f X) (pl' h X)
  | [] => (ratR.one_mul _).symm
  | x :: X => by
    show ratR.mul (ratR.mul (f x) (h x)) (pl' (fun x => ratR.mul (f x) (h x)) X) = ratR.mul (ratR.mul (f x) (pl' f X)) (ratR.mul (h x) (pl' h X))
    rw [pl_ml f h X]
    generalize f x = a
    generalize h x = b
    generalize pl' f X = c
    generalize pl' h X = d
    lib_ring

theorem pl_1 : ∀ X, pl' (fun _ => ratR.one) X = ratR.one
  | [] => rfl
  | x :: X => by
    show ratR.mul ratR.one (pl' (fun _ => ratR.one) X) = ratR.one
    rw [pl_1 X]
    exact ratR.one_mul _

/-- **the order of the coordinates does not matter** -/
theorem pl_cm (f : Nat → Nat → Q) (Y : List Nat) : ∀ X, pl' (fun x => pl' (f x) Y) X = pl' (fun y => pl' (fun x => f x y) X) Y
  | [] => (pl_1 Y).symm
  | x :: X => by
    show ratR.mul (pl' (f x) Y) (pl' (fun x => pl' (f x) Y) X) = pl' (fun y => ratR.mul (f x y) (pl' (fun x => f x y) X)) Y
    rw [pl_cm f Y X, pl_ml]

section
variable (s : St) (σ : St → Nat × Nat → Q) (u : St → Nat → H4 Q)

theorem vd_ap (l' : Oz) : ∀ l : Oz, vD s σ u (l ++ l') = ratR.mul (vD s σ u l) (vD s σ u l')
  | [] => (ratR.one_mul _).symm
  | e :: l => by
    show ratR.mul _ (vD s σ u (l ++ l')) = ratR.mul (ratR.mul _ (vD s σ u l)) (vD s σ u l')
    rw [vd_ap l' l]
    exact (ratR.mul_assoc _ _ _).symm

theorem vd_bd (F : Nat → Oz) : ∀ X, vD s σ u (bd F X) = pl' (fun x => vD s σ u (F x)) X
  | [] => rfl
  | x :: X => by
    show vD s σ u (F x ++ bd F X) = ratR.mul (vD s σ u (F x)) (pl' (fun x => vD s σ u (F x)) X)
    rw [vd_ap, vd_bd F X]
end

/-! ## the exchanged list -/

section
variable (f : St → St) (h : Nat → Nat)

theorem xl_ap (l' : Oz) : ∀ l : Oz, xl f h (l ++ l') = xl f h l ++ xl f h l'
  | [] => rfl
  | e :: l => congrArg (List.cons _) (xl_ap l' l)

theorem xl_bd (F : Nat → Oz) : ∀ X, xl f h (bd F X) = bd (fun x => xl f h (F x)) X
  | [] => rfl
  | x :: X => by
    show xl f h (F x ++ bd F X) = xl f h (F x) ++ bd (fun x => xl f h (F x)) X
    rw [xl_ap, xl_bd F X]

theorem xl_rp (e : St × (Nat × Nat)) : ∀ m, xl f h (rep e m) = rep (f e.1, so (h e.2.1) (h e.2.2)) m
  | 0 => rfl
  | m + 1 => congrArg (List.cons _) (xl_rp e m)

theorem xl_gr (m : Nat) (X Y Z T : List Nat) (p : Nat × Nat) :
    xl f h (gr m X Y Z T p) = bd (fun t => bd (fun z => bd (fun y => bd (fun x => rep (f (x, y, z, t), so (h p.1) (h p.2)) m) X) Y) Z) T :=
  (xl_bd f h _ T).trans (bd_ext _ _ (fun _ => (xl_bd f h _ Z).trans (bd_ext _ _ (fun _ => (xl_bd f h _ Y).trans (bd_ext _ _ (fun _ => (xl_bd f h _ X).trans (bd_ext _ _ (fun _ => xl_rp f h _ m) X)) Y)) Z)) T)
end

/-! ## the grid lies in the box -/

/-- all coordinates are below a -/
def Al (X : List Nat) (a : Nat) : Prop := ∀ x, x ∈ X → x < a

theorem ok_bd (s : St) (F : Nat → Oz) : ∀ X : List Nat, (∀ x, x ∈ X → OkS s (F x)) → OkS s (bd F X)
  | [], _ => fun _ h => nomatch h
  | x :: X, h => fun e he => by
    cases mem_app e _ _ he with
    | inl a => exact h x (List.Mem.head _) e a
    | inr a => exact ok_bd s F X (fun y hy => h y (List.Mem.tail _ hy)) e a

theorem ok_rp (s : St) (a : St × (Nat × Nat)) (h : InS s a.1 ∧ a.2 ∈ pls) : ∀ m, OkS s (rep a m)
  | 0 => fun _ h => nomatch h
  | m + 1 => fun e he => by
    cases he with
    | head => exact h
    | tail _ k => exact ok_rp s a h m e k

theorem ok_gr (m a b c d : Nat) (X Y Z T : List Nat) (p : Nat × Nat) (hX : Al X a) (hY : Al Y b) (hZ : Al Z c) (hT : Al T d) (hp : p ∈ pls) : OkS (a, b, c, d) (gr m X Y Z T p) :=
  ok_bd _ _ T (fun t ht => ok_bd _ _ Z (fun z hz => ok_bd _ _ Y (fun y hy => ok_bd _ _ X (fun x hx => ok_rp _ _ ⟨⟨hX x hx, hY y hy, hZ z hz, hT t ht⟩, hp⟩ m))))

/-! ## the insertion with signs 1 -/

def s1 : St → Nat × Nat → Q := fun _ _ => ratR.one

def Dq (g : Q) (s : St) (l : Oz) : Sq := qd s s1 (b2 g) l

/-- **it depends on the product only** -/
theorem dq_eq (g : Q) (s : St) (l l' : Oz) (hl : OkS s l) (hl' : OkS s l') (h : ∀ u, vD s s1 u l = vD s s1 u l') (q : Nat) : Dq g s l q = Dq g s l' q :=
  int_eq _ _ _ (fun c hc uc => by
    rw [qd_val s s1 (b2 g) q l hl c hc uc, qd_val s s1 (b2 g) q l' hl' c hc uc, h])

/-! ## the exchanges -/

theorem sw23 (g : Q) (m : Nat) (a b c d : Nat) (X Y Z T : List Nat) (p : Nat × Nat) (hX : Al X a) (hY : Al Y b) (hZ : Al Z c) (hT : Al T d) (hp : p ∈ pls) (q : Nat) :
    Dq g (a, b, c, d) (gr m X Y Z T p) q = Dq g (a, b, d, c) (gr m X Y T Z (so (s23 p.1) (s23 p.2))) q := by
  have o := ok_gr m a b c d X Y Z T p hX hY hZ hT hp
  have o' := ok_gr m a b d c X Y T Z (so (s23 p.1) (s23 p.2)) hX hY hT hZ (InsSwap.m23 p hp)
  refine (qd23 (a, b, c, d) s1 (b2 g) _ o q).trans (dq_eq g _ _ _ (ok23 (a, b, c, d) _ o) o' (fun u => ?_) q)
  rw [xl_gr]
  refine (vd_bd _ _ u _ T).trans (Eq.trans ?_ (vd_bd _ _ u _ Z).symm)
  refine (pl_ext _ _ (fun t => vd_bd _ _ u _ Z) T).trans (Eq.trans ?_ (pl_ext _ _ (fun t => vd_bd _ _ u _ T) Z).symm)
  exact pl_cm (fun t z => vD (a, b, d, c) s1 u (bd (fun y => bd (fun x => rep ((x, y, t, z), so (s23 p.1) (s23 p.2)) m) X) Y)) Z T

theorem sw12 (g : Q) (m : Nat) (a b c d : Nat) (X Y Z T : List Nat) (p : Nat × Nat) (hX : Al X a) (hY : Al Y b) (hZ : Al Z c) (hT : Al T d) (hp : p ∈ pls) (q : Nat) :
    Dq g (a, b, c, d) (gr m X Y Z T p) q = Dq g (a, c, b, d) (gr m X Z Y T (so (s12 p.1) (s12 p.2))) q := by
  have o := ok_gr m a b c d X Y Z T p hX hY hZ hT hp
  have o' := ok_gr m a c b d X Z Y T (so (s12 p.1) (s12 p.2)) hX hZ hY hT (InsSwap.m12 p hp)
  refine (qd12 (a, b, c, d) s1 (b2 g) _ o q).trans (dq_eq g _ _ _ (ok12 (a, b, c, d) _ o) o' (fun u => ?_) q)
  rw [xl_gr]
  refine (vd_bd _ _ u _ T).trans (Eq.trans ?_ (vd_bd _ _ u _ T).symm)
  refine pl_ext _ _ (fun t => ?_) T
  refine (vd_bd _ _ u _ Z).trans (Eq.trans ?_ (vd_bd _ _ u _ Y).symm)
  refine (pl_ext _ _ (fun z => vd_bd _ _ u _ Y) Z).trans (Eq.trans ?_ (pl_ext _ _ (fun z => vd_bd _ _ u _ Z) Y).symm)
  exact pl_cm (fun z y => vD (a, c, b, d) s1 u (bd (fun x => rep ((x, z, y, t), so (s12 p.1) (s12 p.2)) m) X)) Y Z

theorem sw01 (g : Q) (m : Nat) (a b c d : Nat) (X Y Z T : List Nat) (p : Nat × Nat) (hX : Al X a) (hY : Al Y b) (hZ : Al Z c) (hT : Al T d) (hp : p ∈ pls) (q : Nat) :
    Dq g (a, b, c, d) (gr m X Y Z T p) q = Dq g (b, a, c, d) (gr m Y X Z T (so (s01 p.1) (s01 p.2))) q := by
  have o := ok_gr m a b c d X Y Z T p hX hY hZ hT hp
  have o' := ok_gr m b a c d Y X Z T (so (s01 p.1) (s01 p.2)) hY hX hZ hT (InsSwap.m01 p hp)
  refine (qd01 (a, b, c, d) s1 (b2 g) _ o q).trans (dq_eq g _ _ _ (ok01 (a, b, c, d) _ o) o' (fun u => ?_) q)
  rw [xl_gr]
  refine (vd_bd _ _ u _ T).trans (Eq.trans ?_ (vd_bd _ _ u _ T).symm)
  refine pl_ext _ _ (fun t => ?_) T
  refine (vd_bd _ _ u _ Z).trans (Eq.trans ?_ (vd_bd _ _ u _ Z).symm)
  refine pl_ext _ _ (fun z => ?_) Z
  refine (vd_bd _ _ u _ Y).trans (Eq.trans ?_ (vd_bd _ _ u _ X).symm)
  refine (pl_ext _ _ (fun y => vd_bd _ _ u _ X) Y).trans (Eq.trans ?_ (pl_ext _ _ (fun y => vd_bd _ _ u _ Y) X).symm)
  exact pl_cm (fun y x => vD (b, a, c, d) s1 u (rep ((y, x, z, t), so (s01 p.1) (s01 p.2)) m)) X Y

theorem nl01 (g : Q) (a b c d q : Nat) : Dq g (a, b, c, d) [] q = Dq g (b, a, c, d) [] q := qd01 (a, b, c, d) s1 (b2 g) [] (fun _ h => nomatch h) q
theorem nl12 (g : Q) (a b c d q : Nat) : Dq g (a, b, c, d) [] q = Dq g (a, c, b, d) [] q := qd12 (a, b, c, d) s1 (b2 g) [] (fun _ h => nomatch h) q
theorem nl23 (g : Q) (a b c d q : Nat) : Dq g (a, b, c, d) [] q = Dq g (a, b, d, c) [] q := qd23 (a, b, c, d) s1 (b2 g) [] (fun _ h => nomatch h) q

/-! ## one direction filled -/

/-- j, ..., j + n − 1 -/
def rng (j : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => j :: rng (j + 1) n
/-- j + 1, j + 3, ..., n of them -/
def ods (j : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => (j + 1) :: ods (j + 1 + 1) n

theorem al_rng (a : Nat) : ∀ n j, j + n ≤ a → Al (rng j n) a
  | 0, _, _ => fun _ h => nomatch h
  | n + 1, j, h => fun x hx => by
    have h' : j + 1 + n ≤ a := by
      rw [show j + 1 + n = j + (n + 1) by lib_nat]
      exact h
    cases hx with
    | head => exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right j n)) (by
        rw [show (j + n).succ = j + (n + 1) from rfl]
        exact h)
    | tail _ k => exact al_rng a n (j + 1) h' x k

theorem al_ods (a : Nat) : ∀ n j, j + (n + n) ≤ a → Al (ods j n) a
  | 0, _, _ => fun _ h => nomatch h
  | n + 1, j, h => fun x hx => by
    have h' : j + 1 + 1 + (n + n) ≤ a := by
      rw [show j + 1 + 1 + (n + n) = j + (n + 1 + (n + 1)) by lib_nat]
      exact h
    cases hx with
    | head => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (j + 1)) (Nat.le_trans (Nat.le_add_right _ _) h')
    | tail _ k => exact al_ods a n (j + 1 + 1) h' x k

/-- the grid of the slice -/
def gs {A : Type} (m : Nat) (X Y Z : List Nat) (p : A) : List (Tr × A) := bd (fun z => bd (fun y => bd (fun x => rep ((x, y, z), p) m) X) Y) Z

theorem mem_bd {A : Type} (P : A → Prop) (F : Nat → List A) : ∀ X : List Nat, (∀ x, x ∈ X → ∀ e, e ∈ F x → P e) → ∀ e, e ∈ bd F X → P e
  | [], _ => fun _ h => nomatch h
  | x :: X, h => fun e he => by
    cases mem_app e _ _ he with
    | inl a => exact h x (List.Mem.head _) e a
    | inr a => exact mem_bd P F X (fun y hy => h y (List.Mem.tail _ hy)) e a

theorem mem_rp {A : Type} (P : A → Prop) (a : A) (h : P a) : ∀ m, ∀ e, e ∈ rep a m → P e
  | 0 => fun _ h => nomatch h
  | m + 1 => fun e he => by
    cases he with
    | head => exact h
    | tail _ k => exact mem_rp P a h m e k

theorem mem_gs {A : Type} (R : A → Prop) (m a b c : Nat) (X Y Z : List Nat) (p : A) (hX : Al X a) (hY : Al Y b) (hZ : Al Z c) (hp : R p) : ∀ e, e ∈ gs m X Y Z p → In (a, b, c) e.1 ∧ R e.2 :=
  mem_bd _ _ Z (fun z hz => mem_bd _ _ Y (fun y hy => mem_bd _ _ X (fun x hx => mem_rp _ _ ⟨⟨hX x hx, hY y hy, hZ z hz⟩, hp⟩ m)))

theorem tba_ap (j : Nat) (l' : List (Tr × Nat)) : ∀ l, ChessBox.ba j (l ++ l') = ChessBox.ba j l ++ ChessBox.ba j l'
  | [] => rfl
  | e :: l => congrArg (List.cons _) (tba_ap j l' l)
theorem tba_bd (j : Nat) (F : Nat → List (Tr × Nat)) : ∀ X, ChessBox.ba j (bd F X) = bd (fun x => ChessBox.ba j (F x)) X
  | [] => rfl
  | x :: X => by
    show ChessBox.ba j (F x ++ bd F X) = _ ++ bd (fun x => ChessBox.ba j (F x)) X
    rw [tba_ap, tba_bd j F X]
theorem tba_rp (j : Nat) (e : Tr × Nat) : ∀ m, ChessBox.ba j (rep e m) = rep ((e.1.1, e.1.2.1, e.1.2.2, j), (e.2, 3)) m
  | 0 => rfl
  | m + 1 => congrArg (List.cons _) (tba_rp j e m)
theorem tba_gs (j m : Nat) (X Y Z : List Nat) (μ : Nat) : ChessBox.ba j (gs m X Y Z μ) = bd (fun z => bd (fun y => bd (fun x => rep ((x, y, z, j), (μ, 3)) m) X) Y) Z :=
  (tba_bd j _ Z).trans (bd_ext _ _ (fun _ => (tba_bd j _ Y).trans (bd_ext _ _ (fun _ => (tba_bd j _ X).trans (bd_ext _ _ (fun _ => tba_rp j _ m) X)) Y)) Z)
theorem tfl (b : List (Tr × Nat)) : ∀ n j, ChessBox.fl b (rp true n) j = bd (fun t => ChessBox.ba t b) (rng j n)
  | 0, _ => rfl
  | n + 1, j => congrArg (fun l => ChessBox.ba j b ++ l) (tfl b n (j + 1))

theorem sba_ap (j : Nat) (l' : List (Tr × (Nat × Nat))) : ∀ l, ChessSlc.ba j (l ++ l') = ChessSlc.ba j l ++ ChessSlc.ba j l'
  | [] => rfl
  | e :: l => congrArg (List.cons _) (sba_ap j l' l)
theorem sba_bd (j : Nat) (F : Nat → List (Tr × (Nat × Nat))) : ∀ X, ChessSlc.ba j (bd F X) = bd (fun x => ChessSlc.ba j (F x)) X
  | [] => rfl
  | x :: X => by
    show ChessSlc.ba j (F x ++ bd F X) = _ ++ bd (fun x => ChessSlc.ba j (F x)) X
    rw [sba_ap, sba_bd j F X]
theorem sba_rp (j : Nat) (e : Tr × (Nat × Nat)) : ∀ m, ChessSlc.ba j (rep e m) = rep ((e.1.1, e.1.2.1, e.1.2.2, j), e.2) m
  | 0 => rfl
  | m + 1 => congrArg (List.cons _) (sba_rp j e m)
theorem sba_gs (j m : Nat) (X Y Z : List Nat) (p : Nat × Nat) : ChessSlc.ba j (gs m X Y Z p) = bd (fun z => bd (fun y => bd (fun x => rep ((x, y, z, j), p) m) X) Y) Z :=
  (sba_bd j _ Z).trans (bd_ext _ _ (fun _ => (sba_bd j _ Y).trans (bd_ext _ _ (fun _ => (sba_bd j _ X).trans (bd_ext _ _ (fun _ => sba_rp j _ m) X)) Y)) Z)
theorem sfl (b : List (Tr × (Nat × Nat))) : ∀ n j, ChessSlc.fl b (ex (rp true n)) j = bd (fun t => ChessSlc.ba t b) (ods j n)
  | 0, _ => rfl
  | n + 1, j => congrArg (fun l => ChessSlc.ba (j + 1) b ++ l) (sfl b n (j + 1 + 1))

/-- the signs of the box of ym/BoxKer are 1 -/
theorem in_dq (L : Tr) (n : Nat) (g : Q) (l : Oz) (hl : OkS (bx L n) l) (q : Nat) : qd (bx L n) (sg4 L s0 (fun _ => no)) (b2 g) l q = Dq g (bx L n) l q :=
  qd_sg (bx L n) _ _ (fun z _ => GBox.all6 (fun p => sg4 L s0 (fun _ => no) z p = s1 z p) rfl rfl rfl rfl rfl rfl) (b2 g) l hl q

theorem ch_cg (a b z a' b' z' : Sq) (k : Nat) (h : Ch a b z k) (ha : ∀ q, a' q = a q) (hb : ∀ q, b' q = b q) (hz : ∀ q, z' q = z q) : Ch a' b' z' k :=
  ChessChn.le_cg _ _ _ _ h (fun q => by rw [ha, hz]) (fun q => by rw [hb, hz])

section
variable (g : Q) (hg : ratO.le ratR.zero g) (m a b c n : Nat) (X Y Z : List Nat) (hX : Al X a) (hY : Al Y b) (hZ : Al Z c)

include hg hX hY hZ in
/-- **a plane that contains the last direction** -/
theorem ft (μ : Nat) (hμ : μ < 3) (k : Nat) (hk : p2 k = n + 1) :
    Ch (Dq g (a, b, c, n + 1) (gr m X Y Z [0] (μ, 3))) (Dq g (a, b, c, n + 1) (gr m X Y Z (rng 0 (p2 k)) (μ, 3))) (Dq g (a, b, c, n + 1) []) k := by
  have h := ChessBox.box_chess (a, b, c) n (gs m X Y Z μ) (mem_gs (fun μ => μ < 3) m a b c X Y Z μ hX hY hZ hμ) g hg s0 FluxSwap.s0_ab k hk
  have hp := TimeIns.p_mem μ hμ
  have e1 : ChessBox.ba 0 (gs m X Y Z μ) = gr m X Y Z [0] (μ, 3) := (tba_gs 0 m X Y Z μ).trans (oz_n _).symm
  have e2 : ChessBox.fl (gs m X Y Z μ) (rp true (p2 k)) 0 = gr m X Y Z (rng 0 (p2 k)) (μ, 3) := (tfl _ (p2 k) 0).trans (bd_ext _ _ (fun t => tba_gs t m X Y Z μ) _)
  have o1 := ok_gr m a b c (n + 1) X Y Z [0] (μ, 3) hX hY hZ (al_rng (n + 1) 1 0 (Nat.succ_le_succ (Nat.zero_le n))) hp
  have o2 := ok_gr m a b c (n + 1) X Y Z (rng 0 (p2 k)) (μ, 3) hX hY hZ (al_rng (n + 1) (p2 k) 0 (by
    rw [Nat.zero_add, hk]
    exact Nat.le_refl _)) hp
  rw [e1, e2] at h
  exact ch_cg _ _ _ _ _ _ k h (fun q => (in_dq (a, b, c) n g _ o1 q).symm) (fun q => (in_dq (a, b, c) n g _ o2 q).symm) (fun q => (in_dq (a, b, c) n g [] (fun _ h => nomatch h) q).symm)

include hg hX hY hZ in
/-- **a plane that does not** -/
theorem fs (p : Nat × Nat) (hp : p ∈ pl3) (k : Nat) (hk : p2 k + p2 k = n + 1) :
    Ch (Dq g (a, b, c, n + 1) (gr m X Y Z [1] p)) (Dq g (a, b, c, n + 1) (gr m X Y Z (ods 0 (p2 k)) p)) (Dq g (a, b, c, n + 1) []) k := by
  have h := ChessSlc.slc_chess (a, b, c) n (gs m X Y Z p) (mem_gs (fun p => p ∈ pl3) m a b c X Y Z p hX hY hZ hp) g hg s0 FluxSwap.s0_ab k hk
  have hp' := TrIns.p6 p hp
  have e1 : ChessSlc.ba 1 (gs m X Y Z p) = gr m X Y Z [1] p := (sba_gs 1 m X Y Z p).trans (oz_n _).symm
  have e2 : ChessSlc.fl (gs m X Y Z p) (ex (rp true (p2 k))) 0 = gr m X Y Z (ods 0 (p2 k)) p := (sfl _ (p2 k) 0).trans (bd_ext _ _ (fun t => sba_gs t m X Y Z p) _)
  have al1 : Al [1] (n + 1) := by
    obtain ⟨r, e⟩ := ChessWord.p2_s k
    refine al_ods (n + 1) 1 0 ?_
    rw [← hk, e, show r + 1 + (r + 1) = 0 + (1 + 1) + (r + r) by lib_nat]
    exact Nat.le_add_right _ _
  have o1 := ok_gr m a b c (n + 1) X Y Z [1] p hX hY hZ al1 hp'
  have o2 := ok_gr m a b c (n + 1) X Y Z (ods 0 (p2 k)) p hX hY hZ (al_ods (n + 1) (p2 k) 0 (by
    rw [Nat.zero_add, hk]
    exact Nat.le_refl _)) hp'
  rw [e1, e2] at h
  exact ch_cg _ _ _ _ _ _ k h (fun q => (in_dq (a, b, c) n g _ o1 q).symm) (fun q => (in_dq (a, b, c) n g _ o2 q).symm) (fun q => (in_dq (a, b, c) n g [] (fun _ h => nomatch h) q).symm)
end

end GridLst
#print axioms GridLst.bd_ext
#print axioms GridLst.pl_ext
#print axioms GridLst.pl_ml
#print axioms GridLst.pl_1
#print axioms GridLst.pl_cm
#print axioms GridLst.vd_ap
#print axioms GridLst.vd_bd
#print axioms GridLst.xl_ap
#print axioms GridLst.xl_bd
#print axioms GridLst.xl_rp
#print axioms GridLst.xl_gr
#print axioms GridLst.ok_bd
#print axioms GridLst.ok_rp
#print axioms GridLst.ok_gr
#print axioms GridLst.dq_eq
#print axioms GridLst.sw23
#print axioms GridLst.sw12
#print axioms GridLst.sw01
#print axioms GridLst.nl01
#print axioms GridLst.nl12
#print axioms GridLst.nl23
#print axioms GridLst.al_rng
#print axioms GridLst.al_ods
#print axioms GridLst.mem_bd
#print axioms GridLst.mem_rp
#print axioms GridLst.mem_gs
#print axioms GridLst.tba_ap
#print axioms GridLst.tba_bd
#print axioms GridLst.tba_rp
#print axioms GridLst.tba_gs
#print axioms GridLst.tfl
#print axioms GridLst.sba_ap
#print axioms GridLst.sba_bd
#print axioms GridLst.sba_rp
#print axioms GridLst.sba_gs
#print axioms GridLst.sfl
#print axioms GridLst.in_dq
#print axioms GridLst.ch_cg
#print axioms GridLst.ft
#print axioms GridLst.fs
