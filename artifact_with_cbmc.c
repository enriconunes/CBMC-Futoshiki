/*
VERIFICATION WITH CBMC
CHECK_SQUARE FAILS in CBMC because it checks if all values are unique, which
is false given that numbers have to appear 3 times each.
*/


#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
  int row;
  int col;
  int (*board)[3];
} parameters;

// Checks if the rows have values between 1 and 3 without repetitions
int walk_rows(parameters *data) {
  for (int i = 0; i < 3; i++) {
    int row[4] = {0};
    for (int j = 0; j < 3; j++) {
      int val = data->board[i][j];
      if (val < 1 || val > 3 || row[val] == 1) return 0;
      row[val] = 1;
    }
  }
  return 1;
}

// Checks if the columns have values between 1 and 3 without repetitions
int walk_cols(parameters *data) {
  for (int i = 0; i < 3; i++) {
    int col[4] = {0};
    for (int j = 0; j < 3; j++) {
      int val = data->board[j][i];
      if (val < 1 || val > 3 || col[val] == 1) return 0;
      col[val] = 1;
    }
  }
  return 1;
}

// Checks if the board has values between 1 and 3 without repetitions
int check_square(int board[3][3]) {
  for (int i1 = 0; i1 < 3; i1++) {
    for (int j1 = 0; j1 < 3; j1++) {
      int val = board[i1][j1];

      if (val < 1 || val > 3) return 0;

      for (int i2 = 0; i2 < 3; i2++) {
        for (int j2 = 0; j2 < 3; j2++) {
          if ((i1 != i2 || j1 != j2) && val == board[i2][j2]) {
            return 0;  // valor repetido
          }
        }
      }
    }
  }
  return 1;
}

#define N 3

int main(void) {
  int board[N][N] = {{0, 0, 0}, {0, 0, 0}, {0, 0, 0}};

  // Checks that the array is initialized with N dimensions and with default value 0
  __CPROVER_assert(
      __CPROVER_forall {
        int i;
        (0 <= i && i < N) ==> __CPROVER_forall {
          int j;
          (0 <= j && j < N) ==> board[i][j] == 0
        }
      },
      "postcondition");

  int board[3][3] = {{1, 2, 3}, {3, 1, 2}, {2, 3, 1}};

  parameters param_rows_cols = {0, 0, board};
  parameters param_square = {0, 0, board};


  /*
    Assertion that will validate the result.
    How the result is validated:
        - write an expression/formula and use quantifiers
   */


  // 1 - checks that there are no repetitions in the rows
  int result_rows = walk_rows(&param_rows_cols);

  __CPROVER_assert(
      __CPROVER_forall {
        int i;
        (0 <= i && i < N) ==> board[i][0] != board[i][1] &&
            board[i][0] != board[i][2] && board[i][1] != board[i][2]
      },
      "postcondition");

  // 2 - checks that there are no repetitions in the columns
  int result_cols = walk_cols(&param_rows_cols);

  __CPROVER_assert(
      __CPROVER_forall {
        int i;
        (0 <= i && i < 3) ==> board[0][i] != board[1][i] &&
            board[0][i] != board[2][i] && board[1][i] != board[2][i]
      },
      "postcondition");

  // 3 - checks the limit between 1 and 3
  int result_square = check_square(&param_square);

  __CPROVER_assert(
      __CPROVER_forall {
        int i;
        (0 <= i && i < 3) ==> __CPROVER_forall {
          int j;
          (0 <= j && j < 3) ==> (0 < board[i][j] && board[i][j] < 4)
        }
      },
      "postcondition");

  /***************************************
  *********COMBINE THE 3 EXPRESSIONS******
  *********GENERALIZE FOR N (3)***********
  ****************************************/

  __CPROVER_assert(
      __CPROVER_forall {
        int i;
        ((0 <= i && i < 3) ==> ((board[i][0] != board[i][1] && board[i][0] != board[i][2] &&
                 board[i][1] != board[i][2]) &&
                (board[0][i] != board[1][i] && board[0][i] != board[2][i] &&
                 board[1][i] != board[2][i])) &&
         __CPROVER_forall {
           int j;
           (0 <= j && j < 3) ==> (0 < board[i][j] && board[i][j] < 4)
         })
      },
      "postcondition");

  __CPROVER_assert(result_rows == 1, "resultado correto");

  __CPROVER_assert(result_cols == 1, "resultado correto");

  /*
    Each number must occur once per row, once per column, and once per sub-square
    (normally 3x3 in a 9x9 grid). In this case, you are checking if all 9
    numbers in the grid are unique, which cannot happen in a 3x3 Sudoku with
    numbers from 1 to 3, because each number has to appear 3 times in total
    (once per row and once per column).
  */

  __CPROVER_assert(result_square == 1, "resultado correto");

  if (result_rows && result_cols && result_square) {
    printf("The 3x3 Sudoku Puzzle is solved!\n");
  } else {
    printf("The 3x3 Sudoku Puzzle is NOT solved.\n");
  }

  return 0;
}
