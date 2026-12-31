/-
  T330 piece 3259. found/Pnp3259 -- chain 3, step C3-7 s4 (TLA9f-18t-3): explicit bounds for the code lengths of the
  front environments. If every number in the input environment r and in the found seed is at most X and every list
  has length at most N, then each entry code is at most EW X N = cL X N + 6X + 20, so the code of env8 r is at most
  envB (EW X N) 14 and the code of envF q r is at most envB (EW X N) 8 (q <= X); envB W k = k (2W + 2) + 2.
    * EW, envB, cons_le, nat_le, list_le, pair_le, allB_mapMd, envr_le, env7_le, env8_le, envF_le.
  CIC dependence: none.
-/
import found.Pnp3257
import found.Pnp2999
import found.Pnp3169
import found.Pnp3221
namespace Found.Pnp3259
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3005 (allB cL codeL)
open Found.Pnp3240 (GI hvF env7 env8 envF)

/-- the bound for one entry code. -/
def EW (X N : Nat) : Nat := cL X N + 6 * X + 20

/-- the bound for an environment code with k entries of code at most W. -/
def envB (W : Nat) : Nat -> Nat
  | 0 => 2
  | k + 1 => W + W + 2 + envB W k

theorem cons_le {G : List Ty} {t : Ty} (a : Ty.D t) (r : Env G) (W E : Nat) (ha : (cV (vc t a)).length <= W)
    (hr : (cV (envCode r)).length <= E) : (cV (envCode (Env.cons a r))).length <= W + W + 2 + E := by
  show (Found.Pnp4.enc (cV (vc t a)) (cV (envCode r))).length <= _
  rw [Found.Owf140.enc_len]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add ha ha) 2) hr

theorem nil_le : (cV (envCode (G := []) Env.nil)).length <= 2 := Nat.le_refl 2

theorem two_le_20 : 2 <= 20 := Nat.le_of_ble_eq_true rfl
theorem e18_le_20 : 18 <= 20 := Nat.le_of_ble_eq_true rfl

theorem nat_le (X N k : Nat) (h : k <= X) : (cV (vc .nat k)).length <= EW X N :=
  Nat.le_trans (Found.Pnp2999.cvN_le k X h) (Nat.add_le_add (Nat.le_add_left (6 * X) (cL X N)) two_le_20)

theorem list_le (X N : Nat) (l : List Nat) (h : allB X l) (hn : l.length <= N) : (cV (vc (.list .nat) l)).length <= EW X N :=
  Nat.le_trans (codeL X N l h hn) (Nat.le_trans (Nat.le_add_right (cL X N) (6 * X)) (Nat.le_add_right _ 20))

theorem e_pair (c : Nat) : 8 + 8 + 2 + c = c + 18 := by lib_nat

theorem pair_le (X N : Nat) (p : Bool × List Nat) (h : allB X p.2) (hn : p.2.length <= N) :
    (cV (vc (.prod .bool (.list .nat)) p)).length <= EW X N := by
  show (Found.Pnp4.enc (cV (vc .bool p.1)) (cV (vc (.list .nat) p.2))).length <= _
  rw [Found.Owf140.enc_len]
  have h1 := Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Found.Pnp3221.cvB_le p.1) (Found.Pnp3221.cvB_le p.1)) 2)
    (codeL X N p.2 h hn)
  rw [e_pair] at h1
  exact Nat.le_trans h1 (Nat.add_le_add (Nat.le_add_right (cL X N) (6 * X)) e18_le_20)

theorem allB_mapMd (q X : Nat) (hq : q <= X) : forall l : List Nat, allB X (Found.Pnp3055.mapMd (q + 1) l)
  | [] => True.intro
  | x :: l => ⟨Nat.le_trans (Nat.le_of_lt_succ (LibMod.md_lt (Nat.succ_pos q) x)) hq, allB_mapMd q X hq l⟩

theorem envr_le (X N : Nat) (r : Env GI) (hE : allB X (r.get .z)) (hEl : (r.get .z).length <= N)
    (h1 : Nat.le (r.get (.s .z)) X) (h2 : Nat.le (r.get (.s (.s .z))) X) (h3 : Nat.le (r.get (.s (.s (.s .z)))) X)
    (h4 : Nat.le (r.get (.s (.s (.s (.s .z))))) X) (h5 : Nat.le (r.get (.s (.s (.s (.s (.s .z)))))) X) :
    (cV (envCode r)).length <= envB (EW X N) 6 := by
  cases r with
  | cons a r1 => cases r1 with
    | cons b r2 => cases r2 with
      | cons c r3 => cases r3 with
        | cons d r4 => cases r4 with
          | cons e r5 => cases r5 with
            | cons f r6 => cases r6 with
              | nil =>
                exact cons_le _ _ _ _ (list_le X N a hE hEl) (cons_le _ _ _ _ (nat_le X N b h1)
                  (cons_le _ _ _ _ (nat_le X N c h2) (cons_le _ _ _ _ (nat_le X N d h3)
                  (cons_le _ _ _ _ (nat_le X N e h4) (cons_le _ _ _ _ (nat_le X N f h5) nil_le)))))

/-- **the code of env7 r is bounded.** -/
theorem env7_le (X N : Nat) (r : Env GI) (hE : allB X (r.get .z)) (hEl : (r.get .z).length <= N)
    (h1 : Nat.le (r.get (.s .z)) X) (h2 : Nat.le (r.get (.s (.s .z))) X) (h3 : Nat.le (r.get (.s (.s (.s .z)))) X)
    (h4 : Nat.le (r.get (.s (.s (.s (.s .z))))) X) (h5 : Nat.le (r.get (.s (.s (.s (.s (.s .z)))))) X) :
    (cV (envCode (env7 r))).length <= envB (EW X N) 7 :=
  cons_le _ _ _ _ (list_le X N _ hE hEl) (cons_le _ _ _ _ (nat_le X N _ h1) (cons_le _ _ _ _ (nat_le X N _ h2)
    (cons_le _ _ _ _ (nat_le X N _ h2) (cons_le _ _ _ _ (nat_le X N _ h3) (cons_le _ _ _ _ (nat_le X N _ h4)
    (cons_le _ _ _ _ (nat_le X N _ h5) nil_le))))))

/-- **the code of env8 r is bounded.** -/
theorem env8_le (X N : Nat) (r : Env GI) (hE : allB X (r.get .z)) (hEl : (r.get .z).length <= N)
    (h1 : Nat.le (r.get (.s .z)) X) (h2 : Nat.le (r.get (.s (.s .z))) X) (h3 : Nat.le (r.get (.s (.s (.s .z)))) X)
    (h4 : Nat.le (r.get (.s (.s (.s (.s .z))))) X) (h5 : Nat.le (r.get (.s (.s (.s (.s (.s .z)))))) X)
    (hg : allB X (hvF r).2) (hgl : (hvF r).2.length <= N) :
    (cV (envCode (env8 r))).length <= envB (EW X N) 14 :=
  cons_le _ _ _ _ (list_le X N _ hE hEl) (cons_le _ _ _ _ (nat_le X N _ h1) (cons_le _ _ _ _ (nat_le X N _ h2)
    (cons_le _ _ _ _ (nat_le X N _ h2) (cons_le _ _ _ _ (nat_le X N _ h3) (cons_le _ _ _ _ (nat_le X N _ h4)
    (cons_le _ _ _ _ (nat_le X N _ h5) (cons_le _ _ _ _ (pair_le X N (hvF r) hg hgl)
    (envr_le X N r hE hEl h1 h2 h3 h4 h5))))))))

/-- **the code of envF q r is bounded.** -/
theorem envF_le (X N q : Nat) (r : Env GI) (hq : q <= X) (hE : allB X (r.get .z)) (hEl : (r.get .z).length <= N)
    (h1 : Nat.le (r.get (.s .z)) X) (h2 : Nat.le (r.get (.s (.s .z))) X) (h3 : Nat.le (r.get (.s (.s (.s .z)))) X)
    (h4 : Nat.le (r.get (.s (.s (.s (.s .z))))) X) (h5 : Nat.le (r.get (.s (.s (.s (.s (.s .z)))))) X)
    (hgl : (hvF r).2.length <= N) :
    (cV (envCode (envF q r))).length <= envB (EW X N) 8 := by
  have hl : (Found.Pnp3055.mapMd (q + 1) (Found.Pnp3057.mulL q (hvF r).2)).length <= N :=
    Nat.le_trans (Nat.le_of_eq ((Found.Pnp3169.len_mapMd _ _).trans (Found.Pnp3057.len_mulL _ _))) hgl
  exact cons_le _ _ _ _ (list_le X N _ (allB_mapMd q X hq _) hl) (env7_le X N r hE hEl h1 h2 h3 h4 h5)

end Found.Pnp3259

#print axioms Found.Pnp3259.cons_le
#print axioms Found.Pnp3259.nil_le
#print axioms Found.Pnp3259.two_le_20
#print axioms Found.Pnp3259.e18_le_20
#print axioms Found.Pnp3259.nat_le
#print axioms Found.Pnp3259.list_le
#print axioms Found.Pnp3259.e_pair
#print axioms Found.Pnp3259.pair_le
#print axioms Found.Pnp3259.allB_mapMd
#print axioms Found.Pnp3259.envr_le
#print axioms Found.Pnp3259.env7_le
#print axioms Found.Pnp3259.env8_le
#print axioms Found.Pnp3259.envF_le
