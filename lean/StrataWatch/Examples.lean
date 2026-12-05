import StrataWatch.Spec

namespace StrataWatch.Examples

def a : Name := 1
def b : Name := 2
def c : Name := 3
def d : Name := 4
def e : Name := 5
def x : Name := 6
def D : Name := 7

def caseFold (n : Name) : Name := if n = D then d else n

def file (ino stamp : Nat) (cstamp : Nat := stamp) : Meta := ⟨ino, .file, stamp, cstamp⟩
def dir (ino : Nat) : Meta := ⟨ino, .dir, 0, 0⟩
def link (ino : Nat) : Meta := ⟨ino, .symlink, 0, 0⟩

def noLocate (t : Table) : Fs := ⟨t, none, id⟩

def folded (t : Table) : Fs := ⟨t, none, caseFold⟩

def locateIn (t : Table) : Fs :=
  ⟨t, some (fun i => (t.find? (fun en => en.2.ino == i)).map (·.1)), id⟩

def touched (ps : List Path) : Batch := ⟨ps, []⟩

def renameShadow : Table := [([a], file 10 1)]
def renameDisk : Table := [([b], file 10 1 2)]

def swapShadow : Table := [([a], file 10 1), ([b], file 11 2)]
def swapDisk : Table := [([a], file 11 2 3), ([b], file 10 1 3)]

def dirShadow : Table := [([d], dir 20), ([d, a], file 10 1), ([d, x], dir 21), ([d, x, b], file 11 1)]
def dirDisk : Table := [([e], dir 20), ([e, a], file 10 1), ([e, x], dir 21), ([e, x, b], file 11 1)]

def linkShadow : Table := [([a], file 10 1)]
def linkDisk : Table := [([a], file 10 1 2), ([b], file 10 1 2)]

def siblingShadow : Table := [([a], file 10 1), ([b], file 10 1)]
def siblingDisk : Table := [([a], file 10 2), ([b], file 10 2)]

def replaceShadow : Table := [([a], file 10 1), ([b], file 11 1)]
def replaceDisk : Table := [([b], file 10 1 2)]

def saveShadow : Table := [([a], file 10 1)]
def saveDisk : Table := [([a], file 12 2)]

def gitDisk : Table := [([gitName], dir 30), ([gitName, a], file 31 1), ([a], file 10 1)]

def caseShadow : Table := [([D], dir 20), ([D, a], file 10 1)]
def caseDisk : Table := [([d], dir 20), ([d, a], file 10 1)]

def overShadow : Table := [([d], dir 20), ([d, a], file 10 1), ([e], dir 21)]
def overDisk : Table := [([e], dir 20), ([e, a], file 10 1)]

def chainShadow : Table := [([a], file 10 1), ([b], file 11 1)]
def chainDisk : Table := [([b], file 10 1 2), ([c], file 11 1 2)]

def backShadow : Table := [([d], dir 20)]
def backDisk : Table := [([d], dir 20), ([d, a], file 10 1)]

def symShadow : Table := [([a], link 40)]
def symMoved : Table := [([b], link 40)]

def seedShadow : Table := [([d], dir 20), ([d, a], link 40), ([e], dir 21)]
def seedDisk : Table := [([e], dir 20), ([e, a], link 40)]

def respellShadow : Table := [([a], file 10 1), ([D], file 11 1)]
def respellDisk : Table := [([d], file 10 1 2)]

def respellLocated : Fs := ⟨respellDisk, some (fun i => if i = 10 then some [d] else none), caseFold⟩

def walkShadow : Table := [([d], dir 20), ([d, b], file 10 1)]
def walkDisk : Table := [([d], dir 20), ([d, b], file 10 2)]

def symDisk : Table := [([a], link 40), ([b], dir 41), ([b, c], file 42 1)]

end StrataWatch.Examples
