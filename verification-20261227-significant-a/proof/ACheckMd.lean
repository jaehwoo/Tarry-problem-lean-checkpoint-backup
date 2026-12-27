import AData

namespace PaperI.IntegerRows.ResidualMd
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
[0, 0, 0, 0, 1296, 0, 1296, 0, 0, 0, 2592, 3888, 5184, 0, 0, 0, 1296, 0, 324, 2592, 3888, 2592, 1296, 0, 648, 648, 648, 648, 1296, 1944, 0, 324, 1296, 162],
[0, 0, 0, 0, 1296, 0, 2592, 0, 0, 0, 5184, 15552, 41472, 0, 0, 0, 10368, 0, 10368, 10368, 31104, 20736, 5184, 0, 10368, 5184, 20736, 2592, 10368, 31104, 0, 5184, 20736, 10368],
[0, 0, 0, 0, 1296, 0, 3888, 0, 0, 0, 7776, 34992, 139968, 0, 0, 0, 34992, 0, 78732, 23328, 104976, 69984, 11664, 0, 52488, 17496, 157464, 5832, 34992, 157464, 0, 26244, 104976, 118098],
[0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 1296, 1296, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2592, 5184, 10368, 0, 20736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3888, 11664, 34992, 0, 104976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1296, 5184, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 4536, 3888, 3240, 1296, 2592, 1296, 0, 0, 0, 0, 1296, 1296, 0, 0, 0, 0, 0, 1296, 0, 0, 1296],
[0, 0, 1296, 10368, 0, 0, 0, 0, 2592, 0, 0, 0, 0, 18144, 31104, 51840, 2592, 82944, 10368, 0, 0, 0, 0, 10368, 5184, 0, 0, 0, 0, 0, 5184, 0, 0, 20736],
[0, 0, 1296, 15552, 0, 0, 0, 0, 3888, 0, 0, 0, 0, 40824, 104976, 262440, 3888, 629856, 34992, 0, 0, 0, 0, 34992, 11664, 0, 0, 0, 0, 0, 11664, 0, 0, 104976],
[1296, 2592, 3888, 5184, 0, 1296, 1296, 1944, 2592, 1296, 0, 0, 0, 3240, 1944, 1134, 3888, 648, 1620, 1296, 1296, 2592, 2592, 972, 2592, 1944, 1296, 1296, 1296, 1296, 1620, 1296, 1944, 972],
[0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3888, 0, 1620, 2592, 3888, 5184, 2592, 0, 2592, 1944, 2592, 1296, 2592, 3888, 0, 1296, 3888, 972],
[0, 1296, 3888, 7776, 0, 0, 0, 1296, 3240, 1296, 0, 0, 0, 5832, 4212, 2916, 3888, 1944, 2592, 0, 0, 1296, 1296, 1944, 3240, 1296, 1296, 0, 0, 0, 2592, 1296, 1296, 1944],
[0, 1296, 7776, 31104, 0, 0, 0, 2592, 12960, 5184, 0, 0, 0, 46656, 67392, 93312, 15552, 124416, 41472, 0, 0, 5184, 2592, 31104, 25920, 5184, 20736, 0, 0, 0, 20736, 10368, 10368, 62208],
[0, 1296, 11664, 69984, 0, 0, 0, 3888, 29160, 11664, 0, 0, 0, 157464, 341172, 708588, 34992, 1417176, 209952, 0, 0, 11664, 3888, 157464, 87480, 11664, 104976, 0, 0, 0, 69984, 34992, 34992, 472392],
[0, 0, 0, 0, 0, 0, 0, 1296, 5184, 5184, 0, 0, 0, 15552, 41472, 77760, 0, 124416, 31104, 0, 0, 0, 0, 31104, 10368, 2592, 20736, 0, 0, 0, 15552, 10368, 5184, 62208],
[0, 0, 0, 0, 0, 0, 0, 1296, 2592, 2592, 0, 0, 0, 3888, 5184, 4860, 0, 3888, 3888, 0, 0, 0, 0, 3888, 2592, 1296, 2592, 0, 0, 0, 3888, 2592, 1296, 3888],
[0, 0, 0, 0, 0, 0, 0, 1296, 7776, 7776, 0, 0, 0, 34992, 139968, 393660, 0, 944784, 104976, 0, 0, 0, 0, 104976, 23328, 3888, 69984, 0, 0, 0, 34992, 23328, 11664, 314928],
[0, 0, 0, 0, 0, 1296, 0, 1296, 1296, 1296, 0, 0, 0, 1296, 1296, 972, 0, 648, 1296, 0, 0, 0, 0, 972, 1296, 1296, 1296, 1296, 1296, 1296, 1296, 1296, 1296, 972],
[0, 0, 0, 0, 0, 1296, 0, 2592, 5184, 5184, 0, 0, 0, 10368, 20736, 31104, 0, 41472, 20736, 0, 0, 0, 0, 15552, 10368, 5184, 20736, 2592, 5184, 10368, 10368, 10368, 10368, 31104],
[1296, 5184, 15552, 41472, 0, 2592, 2592, 7776, 20736, 10368, 0, 0, 0, 51840, 62208, 72576, 31104, 82944, 51840, 5184, 10368, 20736, 10368, 31104, 41472, 15552, 41472, 5184, 10368, 20736, 25920, 20736, 31104, 62208],
[0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15552, 0, 25920, 5184, 15552, 20736, 5184, 0, 20736, 7776, 41472, 2592, 10368, 31104, 0, 10368, 31104, 31104],
[0, 0, 0, 0, 0, 1296, 0, 3888, 11664, 11664, 0, 0, 0, 34992, 104976, 236196, 0, 472392, 104976, 0, 0, 0, 0, 78732, 34992, 11664, 104976, 3888, 11664, 34992, 34992, 34992, 34992, 236196],
[1296, 7776, 34992, 139968, 0, 3888, 3888, 17496, 69984, 34992, 0, 0, 0, 262440, 472392, 826686, 104976, 1417176, 393660, 11664, 34992, 69984, 23328, 236196, 209952, 52488, 314928, 11664, 34992, 104976, 131220, 104976, 157464, 708588],
[0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34992, 0, 131220, 7776, 34992, 46656, 7776, 0, 69984, 17496, 209952, 3888, 23328, 104976, 0, 34992, 104976, 236196]]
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
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 24, 32, 0, 0, 0, 8, 0, 2, 16, 24, 16, 8, 0, 4, 4, 4, 4, 8, 12, 0, 2, 8, 1],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 96, 0, 0, 0, 24, 0, 30, 16, 72, 48, 8, 0, 28, 12, 60, 4, 24, 84, 0, 14, 56, 31],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 4, 0, 25, 0, 12, 8, 0, 0, 12, 2, 50, 0, 4, 36, 0, 6, 24, 45],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 7],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 24, 7, 0, 0, 0, 0, 0, 7, 0, 0, 67],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 48, 96, 96, -24, -23, 72, 48, 48, 48, 48, -59, 48, 72, 121],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0, -64, -8, 11, -48, 0, -32, 0, 32, -5, -32, 0, -33],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, 96, -48, -19, 96, 96, 0, 0, 0, -67, 96, 96, 113],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -16, -48, 13, 0, 96, 0, 0, 0, -3, 32, 32, -79],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -24, -3, 0, 48, 0, 0, 0, -7, 8, 8, -23],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 48, 0, 0, 0, 13, 24, 12, -35],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -33, -312, 0, 0, 0, -74, -148, -74, 220],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, -5, -10, -5, 55],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 24, 24, -143, -266, -122, 1304],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 72, 55, 154, 106, -808],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 97, 208, 112, -1063],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -29, -62, -32, 308],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -13, -17, 131],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -7],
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
[(4, 1296), (6, 1296), (10, 162)],
[(4, 1296), (6, 2592), (10, 324), (11, 324)],
[(4, 1296), (6, 3888), (10, 486), (11, 972), (12, 1944)],
[(3, 1296), (13, 1296)],
[(3, 1296), (13, 2592), (14, 2592)],
[(3, 1296), (13, 3888), (14, 7776), (15, 7776)],
[(2, 1296), (3, 5184), (8, 1296), (13, 4536), (14, -648), (15, 648), (16, 1296)],
[(2, 1296), (3, 10368), (8, 2592), (13, 18144), (14, 12960), (15, -5184), (16, 2592), (17, 2592)],
[(2, 1296), (3, 15552), (8, 3888), (13, 40824), (14, 64152), (15, 29160), (16, 3888), (17, -10368), (18, 2592)],
[(0, 1296), (1, 2592), (2, 3888), (3, 5184), (5, 1296), (6, 1296), (7, 1944), (8, 2592), (9, 1296), (13, 3240), (14, -1296), (15, 1782), (16, 3888), (17, -108), (18, -81), (19, 27)],
[(6, 2592), (16, 7776), (17, 2592), (18, -513), (19, 108), (20, 81)],
[(1, 2592), (2, 7776), (3, 15552), (7, 2592), (8, 6480), (9, 2592), (13, 11664), (14, -3240), (15, 3888), (16, 7776), (17, -216), (18, -81), (21, 27)],
[(1, 1296), (2, 7776), (3, 31104), (7, 2592), (8, 12960), (9, 5184), (13, 46656), (14, 20736), (15, -15552), (16, 15552), (17, 13824), (18, -648), (21, 54), (22, 162)],
[(1, 2592), (2, 23328), (3, 139968), (7, 7776), (8, 58320), (9, 23328), (13, 314928), (14, 367416), (16, 69984), (17, 5832), (18, 13851), (21, 243), (22, 972), (23, 1944)],
[(7, 1296), (8, 5184), (9, 5184), (13, 15552), (14, 25920), (15, -15552), (17, 6912), (18, 432), (24, 432)],
[(7, 1296), (8, 2592), (9, 2592), (13, 3888), (14, 1296), (15, -2916), (17, 2808), (18, -189), (24, 1107), (25, 162)],
[(7, 14256), (8, 85536), (9, 85536), (13, 384912), (14, 1154736), (15, 481140), (17, -320760), (18, 88209), (24, -40095), (25, -8586), (26, 5184)],
[(5, 28512), (7, 28512), (8, 28512), (9, 28512), (13, 28512), (15, -7128), (17, 9504), (23, 297), (24, 19899), (25, 2754), (26, -27216), (27, 1188)],
[(5, 14256), (7, 28512), (8, 57024), (9, 57024), (13, 114048), (14, 114048), (15, -114048), (17, 76032), (23, 2376), (24, 45144), (25, 6480), (26, -10368), (27, 1188), (28, 1188)],
[(0, 14256), (1, 57024), (2, 171072), (3, 456192), (5, 28512), (6, 28512), (7, 85536), (8, 228096), (9, 114048), (13, 570240), (14, 114048), (15, -114048), (16, 342144), (17, 190080), (18, -14256), (19, 1188), (20, 1782), (21, 1188), (23, 5346), (24, 70092), (25, 11016), (26, 33696), (27, 2376), (29, 4752)],
[(6, 14256), (16, 171072), (17, 57024), (18, -2376), (19, 1188), (20, 3564), (21, 1188), (22, -3564), (23, 14256), (24, 116424), (25, 19440), (26, 139968), (27, 3564), (28, -1188), (29, 14256), (30, 4752)],
[(5, 826848), (7, 2480544), (8, 7441632), (9, 7441632), (13, 22324896), (14, 44649792), (15, -5581224), (18, 2790612), (23, 697653), (24, 4883571), (25, 662418), (26, 1916784), (27, 103356), (28, 206712), (29, 413424), (30, 1168992), (31, 85536)],
[(0, 5374512), (1, 32247072), (2, 145111824), (3, 580447296), (5, 16123536), (6, 16123536), (7, 72555912), (8, 290223648), (9, 145111824), (13, 1088338680), (14, 870670944), (15, -272084670), (16, 435335472), (17, 253945692), (18, 18138978), (19, 1007721), (20, 3023163), (21, 2015442), (23, 21162141), (24, 146119545), (25, 23635638), (26, 136317168), (27, 4030884), (29, 16123536), (30, 12787632), (31, 1026432), (32, 3720816)],
[(6, 10749024), (16, 290223648), (17, 96741216), (18, 21162141), (19, 1343628), (20, 7054047), (21, 2687256), (22, -8061768), (23, 52401492), (24, 311721696), (25, 52767936), (26, 392827968), (27, 8061768), (28, -2687256), (29, 48370608), (30, 50779872), (31, 5046624), (32, 22324896), (33, 193482432)]]
def L (i : Fin n) : Sparse n := L0.getD i.val []
def d0 : Vec := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 11, 22, 11, 11, 11, 638, 4147, 8294]
def d (i : Fin n) : ℤ := d0.getD i.val 0
def value : ℤ := -938782598389615178528105489255133373218415568902541702265040870738459379795681613672995215531038155179926591293620224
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
end PaperI.IntegerRows.ResidualMd


namespace PaperI.IntegerRows.ResidualMd
open PaperII.AChart
open PaperII.DChart (atZeroInt)
def rpA (i : Fin 34) : Fin 34 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 22, 30, 13, 21, 29, 12, 20, 28, 10, 16, 11, 19, 27, 25, 17, 33, 15, 23, 18, 24, 31, 26, 32] : List (Fin 34)).getD i.val 0
def rpB (i : Fin 34) : Fin 34 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 19, 21, 16, 13, 10, 27, 20, 25, 29, 22, 17, 14, 11, 28, 30, 24, 32, 23, 18, 15, 12, 31, 33, 26] : List (Fin 34)).getD i.val 0
def rp : Equiv.Perm (Fin 34) :=
  ⟨rpA, rpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
def cpA (i : Fin 34) : Fin 34 := ([0, 3, 9, 19, 2, 1, 6, 4, 10, 5, 8, 18, 33, 20, 21, 22, 24, 23, 26, 16, 31, 28, 13, 12, 25, 14, 30, 7, 17, 32, 11, 15, 29, 27] : List (Fin 34)).getD i.val 0
def cpB (i : Fin 34) : Fin 34 := ([0, 5, 4, 1, 7, 9, 6, 27, 10, 2, 8, 30, 23, 22, 25, 31, 19, 28, 11, 3, 13, 14, 15, 17, 16, 24, 18, 33, 21, 32, 26, 20, 29, 12] : List (Fin 34)).getD i.val 0
def cp : Equiv.Perm (Fin 34) :=
  ⟨cpA, cpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
private theorem literal_0 : ∀ j : Fin 34, treeMatrix .Md (rp 0) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 0 j) := by decide +kernel
private theorem literal_1 : ∀ j : Fin 34, treeMatrix .Md (rp 1) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 1 j) := by decide +kernel
private theorem literal_2 : ∀ j : Fin 34, treeMatrix .Md (rp 2) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 2 j) := by decide +kernel
private theorem literal_3 : ∀ j : Fin 34, treeMatrix .Md (rp 3) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 3 j) := by decide +kernel
private theorem literal_4 : ∀ j : Fin 34, treeMatrix .Md (rp 4) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 4 j) := by decide +kernel
private theorem literal_5 : ∀ j : Fin 34, treeMatrix .Md (rp 5) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 5 j) := by decide +kernel
private theorem literal_6 : ∀ j : Fin 34, treeMatrix .Md (rp 6) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 6 j) := by decide +kernel
private theorem literal_7 : ∀ j : Fin 34, treeMatrix .Md (rp 7) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 7 j) := by decide +kernel
private theorem literal_8 : ∀ j : Fin 34, treeMatrix .Md (rp 8) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 8 j) := by decide +kernel
private theorem literal_9 : ∀ j : Fin 34, treeMatrix .Md (rp 9) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 9 j) := by decide +kernel
private theorem literal_10 : ∀ j : Fin 34, treeMatrix .Md (rp 10) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 10 j) := by decide +kernel
private theorem literal_11 : ∀ j : Fin 34, treeMatrix .Md (rp 11) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 11 j) := by decide +kernel
private theorem literal_12 : ∀ j : Fin 34, treeMatrix .Md (rp 12) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 12 j) := by decide +kernel
private theorem literal_13 : ∀ j : Fin 34, treeMatrix .Md (rp 13) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 13 j) := by decide +kernel
private theorem literal_14 : ∀ j : Fin 34, treeMatrix .Md (rp 14) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 14 j) := by decide +kernel
private theorem literal_15 : ∀ j : Fin 34, treeMatrix .Md (rp 15) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 15 j) := by decide +kernel
private theorem literal_16 : ∀ j : Fin 34, treeMatrix .Md (rp 16) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 16 j) := by decide +kernel
private theorem literal_17 : ∀ j : Fin 34, treeMatrix .Md (rp 17) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 17 j) := by decide +kernel
private theorem literal_18 : ∀ j : Fin 34, treeMatrix .Md (rp 18) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 18 j) := by decide +kernel
private theorem literal_19 : ∀ j : Fin 34, treeMatrix .Md (rp 19) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 19 j) := by decide +kernel
private theorem literal_20 : ∀ j : Fin 34, treeMatrix .Md (rp 20) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 20 j) := by decide +kernel
private theorem literal_21 : ∀ j : Fin 34, treeMatrix .Md (rp 21) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 21 j) := by decide +kernel
private theorem literal_22 : ∀ j : Fin 34, treeMatrix .Md (rp 22) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 22 j) := by decide +kernel
private theorem literal_23 : ∀ j : Fin 34, treeMatrix .Md (rp 23) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 23 j) := by decide +kernel
private theorem literal_24 : ∀ j : Fin 34, treeMatrix .Md (rp 24) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 24 j) := by decide +kernel
private theorem literal_25 : ∀ j : Fin 34, treeMatrix .Md (rp 25) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 25 j) := by decide +kernel
private theorem literal_26 : ∀ j : Fin 34, treeMatrix .Md (rp 26) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 26 j) := by decide +kernel
private theorem literal_27 : ∀ j : Fin 34, treeMatrix .Md (rp 27) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 27 j) := by decide +kernel
private theorem literal_28 : ∀ j : Fin 34, treeMatrix .Md (rp 28) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 28 j) := by decide +kernel
private theorem literal_29 : ∀ j : Fin 34, treeMatrix .Md (rp 29) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 29 j) := by decide +kernel
private theorem literal_30 : ∀ j : Fin 34, treeMatrix .Md (rp 30) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 30 j) := by decide +kernel
private theorem literal_31 : ∀ j : Fin 34, treeMatrix .Md (rp 31) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 31 j) := by decide +kernel
private theorem literal_32 : ∀ j : Fin 34, treeMatrix .Md (rp 32) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 32 j) := by decide +kernel
private theorem literal_33 : ∀ j : Fin 34, treeMatrix .Md (rp 33) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 33 j) := by decide +kernel
theorem actual_abs_det :
    |(minorMatrix .Md (modelStates .Md)).det| = expected .Md := by
  have hdet : (mat A : Matrix (Fin 34) (Fin 34) ℤ).det = value := by
    exact @Eq.ndrec ℕ n (fun k => (mat A : Matrix (Fin k) (Fin k) ℤ).det = value) determinant 34 rfl
  refine link_integer .Md A value rp cp ?_ hdet (by decide +kernel)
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
end PaperI.IntegerRows.ResidualMd

