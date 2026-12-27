import AData

namespace PaperI.IntegerRows.ResidualMe
abbrev n : ℕ := 34
def A : List Vec := [[1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 1296, 1296, 1296, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 2592, 5184, 10368, 20736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 3888, 11664, 34992, 104976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2592, 3888, 5184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5184, 15552, 41472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7776, 34992, 139968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 1296, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 1296, 0, 0, 0, 1296, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 1296, 1296, 1296, 1296, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2592, 0, 5184, 0, 10368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 1296, 0, 0, 0, 2592, 0, 2592, 0, 0, 0, 0, 0, 0, 0, 5184, 5184, 10368, 10368, 20736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 1296, 0, 0, 0, 3888, 0, 3888, 0, 0, 0, 0, 0, 0, 0, 11664, 11664, 34992, 34992, 104976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1296, 0, 0, 0, 1296, 1296, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 1296, 1296, 1296, 1296, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 2592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 1296, 2592, 2592, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 5184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2592, 5184, 10368, 20736, 0, 0, 0, 0, 0],
[0, 0, 1296, 0, 0, 0, 2592, 2592, 0, 0, 5184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5184, 5184, 10368, 10368, 20736, 0, 0, 0, 0, 0],
[0, 0, 1296, 0, 0, 0, 3888, 3888, 0, 0, 11664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11664, 11664, 34992, 34992, 104976, 0, 0, 0, 0, 0],
[1296, 0, 0, 1296, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 1296, 1296, 1296, 1296],
[0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 2592, 3888, 2592, 3888],
[1296, 0, 0, 2592, 2592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5184, 5184, 10368, 10368, 20736],
[0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2592, 5184, 15552, 10368, 31104],
[1296, 0, 0, 3888, 3888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11664, 11664, 34992, 34992, 104976]]
def U : List Vec := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 6, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -3, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 3],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
def L0 : List (Sparse n) := [[(0, 1296)],
[(1, 1296)],
[(2, 1296)],
[(3, 1296)],
[(4, 1296)],
[(5, 1296)],
[(6, 1296)],
[(7, 1296)],
[(8, 1296)],
[(9, 1296)],
[(10, 1296)],
[(11, 1296)],
[(12, 1296)],
[(8, 1296), (12, 1296), (13, 1296)],
[(8, 1296), (12, 2592), (13, 5184), (14, 5184)],
[(8, 1296), (12, 3888), (13, 11664), (14, 23328), (15, 23328)],
[(1, 1296), (16, 1296)],
[(1, 1296), (16, 2592), (17, 7776)],
[(1, 1296), (16, 3888), (17, 23328), (18, 31104)],
[(9, 1296), (19, 1296)],
[(5, 1296), (9, 1296), (11, 1296), (19, 1296), (20, 1296)],
[(9, 1296), (19, 2592), (21, 2592)],
[(5, 1296), (9, 2592), (11, 2592), (19, 5184), (20, 5184), (21, 5184), (22, 5184)],
[(5, 1296), (9, 3888), (11, 3888), (19, 11664), (20, 11664), (21, 23328), (22, 23328), (23, 23328)],
[(2, 1296), (6, 1296), (7, 1296), (10, 1296), (24, 1296)],
[(6, 1296), (10, 2592), (25, 1296)],
[(6, 1296), (10, 5184), (25, 2592), (26, 2592)],
[(2, 1296), (6, 2592), (7, 2592), (10, 5184), (24, 5184), (26, 5184), (27, 5184)],
[(2, 1296), (6, 3888), (7, 3888), (10, 11664), (24, 11664), (26, 23328), (27, 23328), (28, 23328)],
[(0, 1296), (3, 1296), (4, 1296), (29, 1296)],
[(3, 1296), (29, 1296), (30, 1296)],
[(0, 1296), (3, 2592), (4, 2592), (29, 5184), (31, 5184)],
[(3, 1296), (29, 2592), (30, 2592), (31, 7776), (32, 2592)],
[(0, 1296), (3, 3888), (4, 3888), (29, 11664), (31, 23328), (33, 23328)]]
def L (i : Fin n) : Sparse n := L0.getD i.val []
def d0 : Vec := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def d (i : Fin n) : ℤ := d0.getD i.val 0
def value : ℤ := 417236710395384523790269106335614832541518030623351867673351498105981946575858494965775651347128068968856262797164544
private theorem row0 : times (d 0) (load A (0 : Fin n)) = timesRows U (L 0) := by decide +kernel
private theorem row1 : times (d 1) (load A (1 : Fin n)) = timesRows U (L 1) := by decide +kernel
private theorem row2 : times (d 2) (load A (2 : Fin n)) = timesRows U (L 2) := by decide +kernel
private theorem row3 : times (d 3) (load A (3 : Fin n)) = timesRows U (L 3) := by decide +kernel
private theorem row4 : times (d 4) (load A (4 : Fin n)) = timesRows U (L 4) := by decide +kernel
private theorem row5 : times (d 5) (load A (5 : Fin n)) = timesRows U (L 5) := by decide +kernel
private theorem row6 : times (d 6) (load A (6 : Fin n)) = timesRows U (L 6) := by decide +kernel
private theorem row7 : times (d 7) (load A (7 : Fin n)) = timesRows U (L 7) := by decide +kernel
private theorem row8 : times (d 8) (load A (8 : Fin n)) = timesRows U (L 8) := by decide +kernel
private theorem row9 : times (d 9) (load A (9 : Fin n)) = timesRows U (L 9) := by decide +kernel
private theorem row10 : times (d 10) (load A (10 : Fin n)) = timesRows U (L 10) := by decide +kernel
private theorem row11 : times (d 11) (load A (11 : Fin n)) = timesRows U (L 11) := by decide +kernel
private theorem row12 : times (d 12) (load A (12 : Fin n)) = timesRows U (L 12) := by decide +kernel
private theorem row13 : times (d 13) (load A (13 : Fin n)) = timesRows U (L 13) := by decide +kernel
private theorem row14 : times (d 14) (load A (14 : Fin n)) = timesRows U (L 14) := by decide +kernel
private theorem row15 : times (d 15) (load A (15 : Fin n)) = timesRows U (L 15) := by decide +kernel
private theorem row16 : times (d 16) (load A (16 : Fin n)) = timesRows U (L 16) := by decide +kernel
private theorem row17 : times (d 17) (load A (17 : Fin n)) = timesRows U (L 17) := by decide +kernel
private theorem row18 : times (d 18) (load A (18 : Fin n)) = timesRows U (L 18) := by decide +kernel
private theorem row19 : times (d 19) (load A (19 : Fin n)) = timesRows U (L 19) := by decide +kernel
private theorem row20 : times (d 20) (load A (20 : Fin n)) = timesRows U (L 20) := by decide +kernel
private theorem row21 : times (d 21) (load A (21 : Fin n)) = timesRows U (L 21) := by decide +kernel
private theorem row22 : times (d 22) (load A (22 : Fin n)) = timesRows U (L 22) := by decide +kernel
private theorem row23 : times (d 23) (load A (23 : Fin n)) = timesRows U (L 23) := by decide +kernel
private theorem row24 : times (d 24) (load A (24 : Fin n)) = timesRows U (L 24) := by decide +kernel
private theorem row25 : times (d 25) (load A (25 : Fin n)) = timesRows U (L 25) := by decide +kernel
private theorem row26 : times (d 26) (load A (26 : Fin n)) = timesRows U (L 26) := by decide +kernel
private theorem row27 : times (d 27) (load A (27 : Fin n)) = timesRows U (L 27) := by decide +kernel
private theorem row28 : times (d 28) (load A (28 : Fin n)) = timesRows U (L 28) := by decide +kernel
private theorem row29 : times (d 29) (load A (29 : Fin n)) = timesRows U (L 29) := by decide +kernel
private theorem row30 : times (d 30) (load A (30 : Fin n)) = timesRows U (L 30) := by decide +kernel
private theorem row31 : times (d 31) (load A (31 : Fin n)) = timesRows U (L 31) := by decide +kernel
private theorem row32 : times (d 32) (load A (32 : Fin n)) = timesRows U (L 32) := by decide +kernel
private theorem row33 : times (d 33) (load A (33 : Fin n)) = timesRows U (L 33) := by decide +kernel
private theorem rows (i : Fin n) : times (d i) (load A i) = timesRows U (L i) := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
theorem determinant : (mat A : Matrix (Fin n) (Fin n) ℤ).det = value := by
  apply scaled_lu A U L d value _ _ rows
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms determinant
end PaperI.IntegerRows.ResidualMe


namespace PaperI.IntegerRows.ResidualMe
open PaperII.AChart
open PaperII.DChart (atZeroInt)
def rpA (i : Fin 34) : Fin 34 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 27, 33, 14, 22, 30, 20, 17, 28, 25, 32, 15, 18, 26, 23, 31, 13, 16, 21, 24, 29] : List (Fin 34)).getD i.val 0
def rpB (i : Fin 34) : Fin 34 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 29, 16, 24, 30, 20, 25, 13, 19, 31, 17, 27, 32, 22, 26, 14, 21, 33, 18, 28, 23, 15] : List (Fin 34)).getD i.val 0
def rp : Equiv.Perm (Fin 34) :=
  ⟨rpA, rpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
def cpA (i : Fin 34) : Fin 34 := ([0, 1, 3, 4, 2, 9, 10, 6, 19, 20, 21, 13, 24, 28, 31, 33, 5, 12, 23, 25, 16, 29, 18, 32, 8, 14, 17, 26, 30, 7, 11, 22, 15, 27] : List (Fin 34)).getD i.val 0
def cpB (i : Fin 34) : Fin 34 := ([0, 1, 4, 2, 3, 16, 7, 29, 24, 5, 6, 30, 17, 11, 25, 32, 20, 26, 22, 8, 9, 10, 31, 18, 12, 19, 27, 33, 13, 21, 28, 14, 23, 15] : List (Fin 34)).getD i.val 0
def cp : Equiv.Perm (Fin 34) :=
  ⟨cpA, cpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
private theorem literal_0 : ∀ j : Fin 34, treeMatrix .Me (rp 0) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 0 j) := by decide +kernel
private theorem literal_1 : ∀ j : Fin 34, treeMatrix .Me (rp 1) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 1 j) := by decide +kernel
private theorem literal_2 : ∀ j : Fin 34, treeMatrix .Me (rp 2) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 2 j) := by decide +kernel
private theorem literal_3 : ∀ j : Fin 34, treeMatrix .Me (rp 3) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 3 j) := by decide +kernel
private theorem literal_4 : ∀ j : Fin 34, treeMatrix .Me (rp 4) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 4 j) := by decide +kernel
private theorem literal_5 : ∀ j : Fin 34, treeMatrix .Me (rp 5) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 5 j) := by decide +kernel
private theorem literal_6 : ∀ j : Fin 34, treeMatrix .Me (rp 6) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 6 j) := by decide +kernel
private theorem literal_7 : ∀ j : Fin 34, treeMatrix .Me (rp 7) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 7 j) := by decide +kernel
private theorem literal_8 : ∀ j : Fin 34, treeMatrix .Me (rp 8) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 8 j) := by decide +kernel
private theorem literal_9 : ∀ j : Fin 34, treeMatrix .Me (rp 9) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 9 j) := by decide +kernel
private theorem literal_10 : ∀ j : Fin 34, treeMatrix .Me (rp 10) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 10 j) := by decide +kernel
private theorem literal_11 : ∀ j : Fin 34, treeMatrix .Me (rp 11) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 11 j) := by decide +kernel
private theorem literal_12 : ∀ j : Fin 34, treeMatrix .Me (rp 12) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 12 j) := by decide +kernel
private theorem literal_13 : ∀ j : Fin 34, treeMatrix .Me (rp 13) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 13 j) := by decide +kernel
private theorem literal_14 : ∀ j : Fin 34, treeMatrix .Me (rp 14) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 14 j) := by decide +kernel
private theorem literal_15 : ∀ j : Fin 34, treeMatrix .Me (rp 15) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 15 j) := by decide +kernel
private theorem literal_16 : ∀ j : Fin 34, treeMatrix .Me (rp 16) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 16 j) := by decide +kernel
private theorem literal_17 : ∀ j : Fin 34, treeMatrix .Me (rp 17) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 17 j) := by decide +kernel
private theorem literal_18 : ∀ j : Fin 34, treeMatrix .Me (rp 18) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 18 j) := by decide +kernel
private theorem literal_19 : ∀ j : Fin 34, treeMatrix .Me (rp 19) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 19 j) := by decide +kernel
private theorem literal_20 : ∀ j : Fin 34, treeMatrix .Me (rp 20) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 20 j) := by decide +kernel
private theorem literal_21 : ∀ j : Fin 34, treeMatrix .Me (rp 21) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 21 j) := by decide +kernel
private theorem literal_22 : ∀ j : Fin 34, treeMatrix .Me (rp 22) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 22 j) := by decide +kernel
private theorem literal_23 : ∀ j : Fin 34, treeMatrix .Me (rp 23) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 23 j) := by decide +kernel
private theorem literal_24 : ∀ j : Fin 34, treeMatrix .Me (rp 24) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 24 j) := by decide +kernel
private theorem literal_25 : ∀ j : Fin 34, treeMatrix .Me (rp 25) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 25 j) := by decide +kernel
private theorem literal_26 : ∀ j : Fin 34, treeMatrix .Me (rp 26) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 26 j) := by decide +kernel
private theorem literal_27 : ∀ j : Fin 34, treeMatrix .Me (rp 27) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 27 j) := by decide +kernel
private theorem literal_28 : ∀ j : Fin 34, treeMatrix .Me (rp 28) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 28 j) := by decide +kernel
private theorem literal_29 : ∀ j : Fin 34, treeMatrix .Me (rp 29) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 29 j) := by decide +kernel
private theorem literal_30 : ∀ j : Fin 34, treeMatrix .Me (rp 30) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 30 j) := by decide +kernel
private theorem literal_31 : ∀ j : Fin 34, treeMatrix .Me (rp 31) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 31 j) := by decide +kernel
private theorem literal_32 : ∀ j : Fin 34, treeMatrix .Me (rp 32) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 32 j) := by decide +kernel
private theorem literal_33 : ∀ j : Fin 34, treeMatrix .Me (rp 33) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 33 j) := by decide +kernel
theorem actual_abs_det :
    |(minorMatrix .Me (modelStates .Me)).det| = expected .Me := by
  have hdet : (mat A : Matrix (Fin 34) (Fin 34) ℤ).det = value := by
    exact @Eq.ndrec ℕ n (fun k => (mat A : Matrix (Fin k) (Fin k) ℤ).det = value) determinant 34 rfl
  refine link_integer .Me A value rp cp ?_ hdet (by decide +kernel)
  intro i
  fin_cases i
  · exact literal_0
  · exact literal_1
  · exact literal_2
  · exact literal_3
  · exact literal_4
  · exact literal_5
  · exact literal_6
  · exact literal_7
  · exact literal_8
  · exact literal_9
  · exact literal_10
  · exact literal_11
  · exact literal_12
  · exact literal_13
  · exact literal_14
  · exact literal_15
  · exact literal_16
  · exact literal_17
  · exact literal_18
  · exact literal_19
  · exact literal_20
  · exact literal_21
  · exact literal_22
  · exact literal_23
  · exact literal_24
  · exact literal_25
  · exact literal_26
  · exact literal_27
  · exact literal_28
  · exact literal_29
  · exact literal_30
  · exact literal_31
  · exact literal_32
  · exact literal_33
#print axioms actual_abs_det
end PaperI.IntegerRows.ResidualMe

