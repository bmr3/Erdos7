# Cobertura formal de las claves primarias

El [transporte por permutaciones](../Lean/Relabel16.lean) conserva las desigualdades que exige cada clave, con las mismas opciones para la marca de 49 y los dos cortes después del cambio de coordenadas. Esto permite restringir el dominio sin exigir que las marcas secundarias queden fijas.

## Representantes

La elección de una permutación de filas y una de columnas es independiente. La segunda determina la permutación de bloques. Cada elección actúa conjuntamente sobre el código de 7 y sobre el vértice inicial. Las [permutaciones](../Lean/Perms16.lean) respetan la rama, las celdas activas y el bloque eliminado. Las [máscaras](../Lean/Masks16.lean) retienen pares de filas y pares de coordenadas verticales. El kernel verifica que, para cada par, existe una permutación que lo lleva a una posición retenida. Esta verificación no requiere confiar en cómo se calcularon las máscaras.

[List16.lean](../Lean/List16.lean) combina ambos tipos de pares con las dos ramas. Demuestra que las listas de cada forma no tienen repeticiones y suman 40 698 elementos. [Canonical16.lean](../Lean/Canonical16.lean) prueba la equivalencia entre verificar esos representantes y todas las 235 200 claves de partida. Para ese resultado basta la cobertura. La comprobación externa contrasta también los representantes con los mínimos lexicográficos de las órbitas.

## Partición

[Domain16.lean](../Lean/Domain16.lean) prueba que codificar una clave mediante los tres números de forma, código de 7 y vértice conserva el recuento. [Scan16.lean](../Lean/Scan16.lean) comprueba por reducción en el kernel que las listas intermedia y condicionada están contenidas en este dominio. Cada lista tiene elementos distintos y ambas son disjuntas. La función `separator16` se usa solo para demostrar la disjunción. Puede dar el mismo resultado en otras claves.

[Partition16.lean](../Lean/Partition16.lean) certifica la partición siguiente. La clase inicial se define por complemento dentro del dominio de 40 698 claves.

| Clase | Claves | Condición pendiente |
|---|---:|---|
| Inicial | 38 586 | `Regime16 coarse16` |
| Intermedia | 209 | `Regime16 middle16` |
| Ordinaria | 1 900 | `Regime16 ordinary16` |
| Especial | 3 | `Regime16 special16` |

[Regimes16.lean](../Lean/Regimes16.lean) prueba que la conjunción de estas cuatro condiciones equivale a `Primary15`. Cada condición exige comprobar las desigualdades espaciales en su clase. La pertenencia a las listas, su cardinal y su disjunción están demostrados sin atribuir validez aritmética al cálculo externo.

## Reproducción de los datos

Desde la raíz del repositorio y con un resumen producido por `primary16.py --summary`, ejecutar

```sh
python3 exact/partition16.py exact/summary16.json --check
```

El script reconstruye las 209 claves intermedias y los separadores a partir del resumen y de las 1 903 claves condicionadas. Sin el argumento `--check`, regenera [PartitionData16.lean](../Lean/PartitionData16.lean). La clasificación numérica inicial solo propone la partición. La equivalencia demostrada se mantiene incluso si más adelante resulta necesario cambiar la regla propuesta para algunas claves.
