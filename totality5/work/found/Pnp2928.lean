/-
  T330 piece 2928. found/Pnp2928 -- cell 3, step C2e-5d: the level loop.
  LP = [pop 46 233 1 1] ++ (shiftL 1 LV ++ [jmp 0]) runs LV once for each bit of the counter register 46. The list
  register 31 holds the levels innermost first, five words each (encL); GoodAll asks of each level (M, d, G) the
  conditions of level_run (Pnp2927) with P the modulus of the level just inside (0 for the first). lp_run: the loop
  ends at 233 with z' on 30, val z' = fzL 0 Ls (val z), all scratch registers empty again, every other register unchanged, in at most |Ls| ((W + 1)(25 W + 98) + 26) + 1 steps. fz_zS turns fzL into zS (Pnp2923) of the moduli
  outermost first, so maj_z (Pnp2923) reads off majZ.
    * Good, GoodAll, encL, fzL, msOf, revN, LP, fLV, fz_zS, lp_run, lp_val.
  CIC dependence: none.
-/
import found.Pnp2927
namespace Found.Pnp2928
set_option autoImplicit false
open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_pop0 run1I_pop1 run1I_popE)
open Found.Pnp2882 (shiftL)
open Found.Pnp2883 (fragAt_head fragAt_skip runsI_fragI)
open Found.Pnp2869 (rep)
open Found.Pnp2873 (val)
open Found.Pnp2876 (encW)
open Found.Pnp2917 (notL)
open Found.Pnp2925 (LV)
open Found.Pnp2923 (lvl offs zS)
open Found.Pnp2927 (beq_lt beq_gt level_run)

abbrev Lev := List Bool × List Bool × List Bool

/-- the conditions of level_run on one level (M, d, G), with P the modulus just inside. -/
def Good (W p : Nat) (L : Lev) : Prop :=
  L.1.length = W + 1 /\ 0 < val L.1 /\ val L.1 + val L.1 <= 2 ^ W /\ L.2.1.length = W + 1 /\
  val L.2.1 = p * (val L.1 - 1) /\ val L.2.1 < 2 ^ W /\ L.2.2.length = W + 1 /\ val L.2.2 < 2 ^ W /\
  Exists fun H : Nat => val L.2.2 = H + 1 /\ 2 * H <= val L.1 /\ val L.1 < 2 * H + 2

def GoodAll (W : Nat) : Nat -> List Lev -> Prop
  | _, [] => True
  | p, L :: Ls => Good W p L /\ GoodAll W (val L.1) Ls

/-- the levels on the list register, innermost first. -/
def encL (W : Nat) : List Lev -> List Bool -> List Bool
  | [], r => r
  | L :: Ls, r => encW (notL L.1) ++ (encW L.2.1 ++ (encW (rep (W + 1) false) ++ (encW (notL L.2.2) ++
      (encW L.1 ++ encL W Ls r))))

def fzL : Nat -> List Lev -> Nat -> Nat
  | _, [], z => z
  | p, L :: Ls, z => fzL (val L.1) Ls (lvl (val L.1) p z)

def msOf : List Lev -> List Nat
  | [] => []
  | L :: Ls => val L.1 :: msOf Ls

def revN : List Nat -> List Nat -> List Nat
  | [], a => a
  | m :: l, a => revN l (m :: a)

def LP : List Ins := [.pop 46 233 1 1] ++ (shiftL 1 LV ++ [.jmp 0])

theorem fLV : Found.Pnp21.Frag LP 1 LV := by
  have f := fragAt_skip [.pop 46 233 1 1] _ 0 1 LV (fragAt_head 1 LV [.jmp 0])
  exact f

theorem fz_zS : forall (Ls : List Lev) (Ms : List Nat) (c : Nat),
    fzL (offs Ms) Ls (zS Ms c) = zS (revN (msOf Ls) Ms) c
  | [], _, _ => rfl
  | L :: Ls, Ms, c => fz_zS Ls (val L.1 :: Ms) c

/-- **The level loop.** -/
theorem lp_run (W : Nat) (rest : List Bool) : forall (Ls : List Lev) (p : Nat) (z k : List Bool) (x : Nat -> List Bool),
    GoodAll W p Ls -> x 31 = encL W Ls rest -> x 30 = z -> z.length = W + 1 -> val z < 2 ^ W ->
    x 46 = k -> k.length = Ls.length ->
    x 21 = [] -> x 22 = [] -> x 23 = [] -> x 24 = [] -> x 25 = [] -> x 26 = [] -> x 27 = [] -> x 29 = [] -> x 32 = [] -> x 33 = [] -> x 34 = [] -> x 35 = [] -> x 36 = [] -> x 38 = [] -> x 39 = [] -> x 40 = [] -> x 41 = [] -> x 42 = [] -> x 43 = [] -> x 44 = [] -> x 45 = [] ->
    Exists fun n : Nat => Exists fun y : Nat -> List Bool => Exists fun z' : List Bool =>
      n <= Ls.length * ((W + 1) * (25 * W + 98) + 26) + 1 /\ RunsI LP n 0 x 233 y /\ y 30 = z' /\
      z'.length = W + 1 /\ val z' = fzL p Ls (val z) /\ val z' < 2 ^ W /\ y 31 = rest /\ y 46 = [] /\
      y 21 = [] /\ y 22 = [] /\ y 23 = [] /\ y 24 = [] /\ y 25 = [] /\ y 26 = [] /\ y 27 = [] /\ y 29 = [] /\ y 32 = [] /\ y 33 = [] /\ y 34 = [] /\ y 35 = [] /\ y 36 = [] /\ y 38 = [] /\ y 39 = [] /\ y 40 = [] /\ y 41 = [] /\ y 42 = [] /\ y 43 = [] /\ y 44 = [] /\ y 45 = [] /\
      (forall i, Nat.beq i 21 = false -> Nat.beq i 22 = false -> Nat.beq i 23 = false -> Nat.beq i 24 = false -> Nat.beq i 25 = false -> Nat.beq i 26 = false -> Nat.beq i 27 = false -> Nat.beq i 29 = false -> Nat.beq i 30 = false -> Nat.beq i 31 = false -> Nat.beq i 32 = false -> Nat.beq i 33 = false -> Nat.beq i 34 = false -> Nat.beq i 35 = false -> Nat.beq i 36 = false -> Nat.beq i 38 = false -> Nat.beq i 39 = false -> Nat.beq i 40 = false -> Nat.beq i 41 = false -> Nat.beq i 42 = false -> Nat.beq i 43 = false -> Nat.beq i 44 = false -> Nat.beq i 45 = false -> Nat.beq i 46 = false -> y i = x i)
  | [], p, z, k, x, _, h31, h30, hz, hzl, h46, hk, h21, h22, h23, h24, h25, h26, h27, h29, h32, h33, h34, h35, h36, h38, h39, h40, h41, h42, h43, h44, h45 => by
    have hk0 : k = [] := by
      cases k with
      | nil => rfl
      | cons _ _ => exact Nat.noConfusion hk
    rw [hk0] at h46
    exact ⟨1, x, z, Nat.le_add_left 1 _, run1I_popE LP 0 46 233 1 1 rfl x h46, h30, hz, rfl, hzl, h31, h46,
      h21, h22, h23, h24, h25, h26, h27, h29, h32, h33, h34, h35, h36, h38, h39, h40, h41, h42, h43, h44, h45, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  | L :: Ls, p, z, k, x, hg, h31, h30, hz, hzl, h46, hk, h21, h22, h23, h24, h25, h26, h27, h29, h32, h33, h34, h35, h36, h38, h39, h40, h41, h42, h43, h44, h45 => by
    have ⟨⟨hM, hm0, hmm, hd, hdv, hdlt, hG, hGlt, H, hGv, hH1, hH2⟩, hgs⟩ := hg
    cases k with
    | nil => exact Nat.noConfusion hk
    | cons b t =>
    have ht : t.length = Ls.length := Nat.succ.inj hk
    have s1 : RunsI LP 1 0 x 1 (upd x 46 t) := by
      cases b with
      | false => exact run1I_pop0 LP 0 46 233 1 1 rfl x t h46
      | true => exact run1I_pop1 LP 0 46 233 1 1 rfl x t h46
    have o : forall i, Nat.beq i 46 = false -> upd x 46 t i = x i := fun i hi => upd_other x 46 i t hi
    have ⟨nL, y, z1, hnL, qL, a30, a1l, a1v, a1lt, a31, a21, a22, a23, a24, a25, a26, a27, a29, a32, a33, a34, a35, a36, a38, a39, a40, a41, a42, a43, a44, a45, aO⟩ :=
      level_run W p H L.1 L.2.1 L.2.2 z (encL W Ls rest) hM hm0 hmm hd hdv hdlt hG hGv hGlt hH1 hH2 hz hzl
        (upd x 46 t) ((o 31 rfl).trans h31) ((o 30 rfl).trans h30)
        ((o 21 rfl).trans h21) ((o 22 rfl).trans h22) ((o 23 rfl).trans h23) ((o 24 rfl).trans h24) ((o 25 rfl).trans h25) ((o 26 rfl).trans h26) ((o 27 rfl).trans h27) ((o 29 rfl).trans h29) ((o 32 rfl).trans h32) ((o 33 rfl).trans h33) ((o 34 rfl).trans h34) ((o 35 rfl).trans h35) ((o 36 rfl).trans h36) ((o 38 rfl).trans h38) ((o 39 rfl).trans h39) ((o 40 rfl).trans h40) ((o 41 rfl).trans h41) ((o 42 rfl).trans h42) ((o 43 rfl).trans h43) ((o 44 rfl).trans h44) ((o 45 rfl).trans h45)
    have qL' := runsI_fragI LP 1 LV fLV nL 0 231 _ y qL
    have q4 := run1I_jmp LP 232 0 rfl y
    have e46 : y 46 = t := (aO 46 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (upd_same x 46 t)
    have ⟨n2, y', z', hn2, q5, b30, bl, bv, blt, b31, b46, b21, b22, b23, b24, b25, b26, b27, b29, b32, b33, b34, b35, b36, b38, b39, b40, b41, b42, b43, b44, b45, bO⟩ :=
      lp_run W rest Ls (val L.1) z1 t y hgs a31 a30 a1l a1lt e46 ht a21 a22 a23 a24 a25 a26 a27 a29 a32 a33 a34 a35 a36 a38 a39 a40 a41 a42 a43 a44 a45
    have all := runsI_seq _ _ _ 0 0 233 x y y' (runsI_seq _ _ 1 0 232 0 x y y
      (runsI_seq _ 1 _ 0 1 232 x _ y s1 qL') q4) q5
    refine ⟨_, y', z', ?_, all, b30, bl, ?_, blt, b31, b46, b21, b22, b23, b24, b25, b26, b27, b29, b32, b33, b34, b35, b36, b38, b39, b40, b41, b42, b43, b44, b45, ?_⟩
    · have h1 : 1 + nL + 1 + n2 <= 1 + ((W + 1) * (25 * W + 98) + 24) + 1 +
          (Ls.length * ((W + 1) * (25 * W + 98) + 26) + 1) :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hnL 1) 1) hn2
      refine Nat.le_trans h1 (Nat.le_of_eq ?_)
      show _ = (Ls.length + 1) * ((W + 1) * (25 * W + 98) + 26) + 1
      generalize Ls.length = q
      generalize (W + 1) * (25 * W + 98) = B
      lib_nat
    · rw [bv, a1v]; rfl
    · intro i i21 i22 i23 i24 i25 i26 i27 i29 i30 i31 i32 i33 i34 i35 i36 i38 i39 i40 i41 i42 i43 i44 i45 i46
      rw [bO i i21 i22 i23 i24 i25 i26 i27 i29 i30 i31 i32 i33 i34 i35 i36 i38 i39 i40 i41 i42 i43 i44 i45 i46, aO i i21 i22 i23 i24 i25 i26 i27 i29 i30 i31 i32 i33 i34 i35 i36 i38 i39 i40 i41 i42 i43 i44 i45, o i i46]

/-- **The value read off the loop: the zS of the moduli, outermost first.** -/
theorem lp_val (Ls : List Lev) (c : Nat) : fzL 0 Ls c = zS (revN (msOf Ls) []) c := fz_zS Ls [] c

end Found.Pnp2928

#print axioms Found.Pnp2928.fLV
#print axioms Found.Pnp2928.fz_zS
#print axioms Found.Pnp2928.lp_run
#print axioms Found.Pnp2928.lp_val
