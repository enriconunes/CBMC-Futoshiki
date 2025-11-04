#include <assert.h>
#include <stdbool.h>

/*
  Resolver Futoshiki 5x5 com CBMC por model checking:

  Estratégia:
  - Cada célula grid[i][j] é um inteiro não-determinístico.
  - Restringimos o domínio 1..5 com __CPROVER_assume.
  - Impomos "linha distinta" e "coluna distinta" (quadrado latino).
  - Impomos as mesmas desigualdades e valores fixos do código em Z3.
  - No fim, usamos __CPROVER_assert(0, ...) apenas para forçar o CBMC
    a imprimir um traço (contraexemplo) contendo uma atribuição que
    satisfaz TODAS as restrições assumidas.

  Observação:
  - CBMC não "executa" prints; a forma típica de obter o modelo é via --trace
    após uma asserção que falha.
*/

#define N 5

// Função nativa do CBMC para criar inteiros não-determinísticos.
// (Você também pode usar __CPROVER_nondet_int() diretamente.)
int __CPROVER_nondet_int(void);

int main(void)
{
    int grid[N][N];

    // 1) Variáveis simbólicas: cada célula é não-determinística
    //    (o CBMC escolherá valores que satisfaçam as restrições).
    for (int i = 0; i < N; i++)
    {
        for (int j = 0; j < N; j++)
        {
            grid[i][j] = __CPROVER_nondet_int();

            // 2) Domínio do Futoshiki/Quadrado Latino: 1..N
            __CPROVER_assume(grid[i][j] >= 1 && grid[i][j] <= N);
        }
    }

    // 3) Restrição de linhas: todos distintos em cada linha
    //    (Distinct em nível de pares j<k).
    for (int i = 0; i < N; i++)
    {
        for (int j = 0; j < N; j++)
        {
            for (int k = j + 1; k < N; k++)
            {
                __CPROVER_assume(grid[i][j] != grid[i][k]);
            }
        }
    }

    // 4) Restrição de colunas: todos distintos em cada coluna
    for (int j = 0; j < N; j++)
    {
        for (int i = 0; i < N; i++)
        {
            for (int k = i + 1; k < N; k++)
            {
                __CPROVER_assume(grid[i][j] != grid[k][j]);
            }
        }
    }

    // 5) Restrições adicionais (mesmas do teu Z3):
    //    Desigualdades:
    //    (0,0) > (0,1)
    __CPROVER_assume(grid[0][0] > grid[0][1]);

    //    (2,0) > (0,3)
    __CPROVER_assume(grid[2][0] > grid[0][3]);

    //    (0,3) > (0,4)
    __CPROVER_assume(grid[0][3] > grid[0][4]);

    //    Valores fixos:
    //    (1,0) == 4
    __CPROVER_assume(grid[1][0] == 4);

    //    (2,2) == 4
    __CPROVER_assume(grid[2][2] == 4);

    //    (3,4) == 4
    __CPROVER_assume(grid[3][4] == 4);

    //    (1,4) == 2
    __CPROVER_assume(grid[1][4] == 2);

    /*
      6) (Opcional) Se quiser também "provar" as propriedades, você
         poderia transformar algumas em __CPROVER_assert(...),
         mas para extrair o modelo preferimos manter tudo como assume
         e, no final, forçar uma falha proposital.
    */

    // 7) Forçar o CBMC a imprimir o traço com a solução encontrada:
    //    Esta asserção falha sempre; com --trace, o CBMC mostrará os
    //    valores de grid[i][j] que satisfazem TODAS as assumes acima.
    __CPROVER_assert(0, "Imprimir um modelo que satisfaz as restricoes");

    return 0;
}
